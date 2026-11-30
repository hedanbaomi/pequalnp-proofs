import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100084__k9_aux.Core

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Fn := (Fin 5 → Bool) → Bool
def con (c : Bool) : Fn := fun _ => c
def lit (i : Fin 5) (s : Bool) : Fn := fun v => xor (v i) s
def sg (u : Fn) (s : Bool) : Fn := fun v => xor (u v) s
def An (a b : Fn) : Fn := fun v => a v && b v
def rs (x : Fin 5) (c : Bool) (u : Fn) : Fn := fun v => u (Function.update v x c)

def Av (g : ℕ → Fn) (k : ℕ) : Set Fn := {h | (∃ c, h = con c) ∨ (∃ i s, h = lit i s) ∨ ∃ j, j < k ∧ ∃ s, h = sg (g j) s}
def AvE (g : ℕ → Fn) (k i : ℕ) : Set Fn := {h | (∃ c, h = con c) ∨ (∃ i s, h = lit i s) ∨ ∃ j, j < k ∧ j ≠ i ∧ ∃ s, h = sg (g j) s}
def Ch (g : ℕ → Fn) (k : ℕ) : Prop := ∀ i, i < k → ∃ a ∈ Av g i, ∃ b ∈ Av g i, g i = An a b
def Comp (f : Fn) (k : ℕ) : Prop := ∃ g, Ch g k ∧ f ∈ Av g k

theorem sg_sg (u : Fn) (s t : Bool) : sg (sg u s) t = sg u (xor s t) := by
  funext v; simp [sg]
theorem sg_con (c s : Bool) : sg (con c) s = con (xor c s) := rfl
theorem sg_lit (i : Fin 5) (s t : Bool) : sg (lit i s) t = lit i (xor s t) := by
  funext v; simp [sg, lit]
theorem sg_false (u : Fn) : sg u false = u := by funext v; simp [sg]
theorem An_comm (a b : Fn) : An a b = An b a := by funext v; simp [An, Bool.and_comm]

theorem Av_con (g : ℕ → Fn) (k : ℕ) (c : Bool) : con c ∈ Av g k := Or.inl ⟨c, rfl⟩
theorem Av_lit (g : ℕ → Fn) (k : ℕ) (i : Fin 5) (s : Bool) : lit i s ∈ Av g k := Or.inr (Or.inl ⟨i, s, rfl⟩)
theorem Av_gate (g : ℕ → Fn) (k j : ℕ) (h : j < k) (s : Bool) : sg (g j) s ∈ Av g k := Or.inr (Or.inr ⟨j, h, s, rfl⟩)

theorem Av_sg {g : ℕ → Fn} {k : ℕ} {h : Fn} (hh : h ∈ Av g k) (s : Bool) : sg h s ∈ Av g k := by
  rcases hh with ⟨c, rfl⟩ | ⟨i, t, rfl⟩ | ⟨j, hj, t, rfl⟩
  · rw [sg_con]; exact Av_con _ _ _
  · rw [sg_lit]; exact Av_lit _ _ _ _
  · rw [sg_sg]; exact Av_gate _ _ _ hj _

theorem Av_mono {g : ℕ → Fn} {k l : ℕ} (h : k ≤ l) : Av g k ⊆ Av g l := by
  rintro u (hc | hl | ⟨j, hj, hs⟩)
  · exact Or.inl hc
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr ⟨j, by omega, hs⟩)

theorem Av_congr {g g' : ℕ → Fn} {k : ℕ} (h : ∀ j, j < k → g j = g' j) : Av g k ⊆ Av g' k := by
  rintro u (hc | hl | ⟨j, hj, s, rfl⟩)
  · exact Or.inl hc
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr ⟨j, hj, s, by rw [h j hj]⟩)

theorem prune (g : ℕ → Fn) : ∀ k, Ch g k → ∀ R : Finset ℕ, (∀ i ∈ R, i < k ∧ g i ∈ Av g i) →
    ∃ g' k', Ch g' k' ∧ k' + R.card = k ∧ Av g k ⊆ Av g' k' := by
  intro k
  induction k with
  | zero =>
    intro _ R hR
    have : R = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => absurd (hR i hi).1 (by omega)
    subst this
    exact ⟨g, 0, fun i hi => absurd hi (by omega), by simp, fun _ h => h⟩
  | succ k ih =>
    intro hC R hR
    have hC' : Ch g k := fun i hi => hC i (by omega)
    by_cases hk : k ∈ R
    · obtain ⟨g', k', h1, h2, h3⟩ := ih hC' (R.erase k) fun i hi => by
        have hiR := Finset.mem_of_mem_erase hi
        have := (hR i hiR).1
        have hne := Finset.ne_of_mem_erase hi
        exact ⟨by omega, (hR i hiR).2⟩
      have hc := Finset.card_erase_of_mem hk
      have hp : 0 < R.card := Finset.card_pos.2 ⟨k, hk⟩
      refine ⟨g', k', h1, by omega, ?_⟩
      rintro u (hc | hl | ⟨j, hj, s, rfl⟩)
      · exact Or.inl hc
      · exact Or.inr (Or.inl hl)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact h3 (Av_gate _ _ _ h _)
        · exact Av_sg (h3 (hR _ hk).2) s
    · obtain ⟨g', k', h1, h2, h3⟩ := ih hC' R fun i hi => by
        have := (hR i hi).1
        have : i ≠ k := fun h => hk (h ▸ hi)
        exact ⟨by omega, (hR i hi).2⟩
      let g2 : ℕ → Fn := fun i => if i < k' then g' i else g k
      have e : ∀ j, j < k' → g' j = g2 j := fun j hj => by simp only [g2, if_pos hj]
      have hlast : g2 k' = g k := by simp [g2]
      refine ⟨g2, k' + 1, ?_, by omega, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · obtain ⟨a, ha, b, hb, hab⟩ := h1 i h
          have e' : ∀ j, j < i → g' j = g2 j := fun j hj => e j (by omega)
          exact ⟨a, Av_congr e' ha, b, Av_congr e' hb, by rw [← e i h]; exact hab⟩
        · obtain ⟨a, ha, b, hb, hab⟩ := hC k (by omega)
          exact ⟨a, Av_congr e (h3 ha), b, Av_congr e (h3 hb), by rw [hlast]; exact hab⟩
      · rintro u (hc | hl | ⟨j, hj, s, rfl⟩)
        · exact Or.inl hc
        · exact Or.inr (Or.inl hl)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
          · exact Av_mono (by omega) (Av_congr e (h3 (Av_gate _ _ _ h _)))
          · rw [← hlast]; exact Av_gate _ _ _ (by omega) _

theorem rs_sg (x : Fin 5) (c : Bool) (u : Fn) (s : Bool) : rs x c (sg u s) = sg (rs x c u) s := rfl
theorem rs_con (x : Fin 5) (c d : Bool) : rs x c (con d) = con d := rfl
theorem rs_An (x : Fin 5) (c : Bool) (a b : Fn) : rs x c (An a b) = An (rs x c a) (rs x c b) := rfl
theorem rs_lit_ne {x i : Fin 5} (h : i ≠ x) (c s : Bool) : rs x c (lit i s) = lit i s := by
  funext v; simp [rs, lit, Function.update_of_ne h]
theorem rs_lit_eq (x : Fin 5) (c s : Bool) : rs x c (lit x s) = con (xor c s) := by
  funext v; simp [rs, lit, con]

theorem rs_Av {g : ℕ → Fn} {k : ℕ} {h : Fn} (x : Fin 5) (c : Bool) (hh : h ∈ Av g k) : rs x c h ∈ Av (fun i => rs x c (g i)) k := by
  rcases hh with ⟨d, rfl⟩ | ⟨i, t, rfl⟩ | ⟨j, hj, t, rfl⟩
  · exact Av_con _ _ _
  · by_cases hi : i = x
    · subst hi; rw [rs_lit_eq]; exact Av_con _ _ _
    · rw [rs_lit_ne hi]; exact Av_lit _ _ _ _
  · exact Av_gate (fun i => rs x c (g i)) _ _ hj _

theorem rs_Ch {g : ℕ → Fn} {k : ℕ} (x : Fin 5) (c : Bool) (h : Ch g k) : Ch (fun i => rs x c (g i)) k := by
  intro i hi
  obtain ⟨a, ha, b, hb, hab⟩ := h i hi
  exact ⟨_, rs_Av x c ha, _, rs_Av x c hb, by show rs x c (g i) = _; rw [hab]; rfl⟩

theorem kill {g : ℕ → Fn} {k : ℕ} {f : Fn} (hC : Ch g k) (hf : f ∈ Av g k) (x : Fin 5) (c : Bool) (R : Finset ℕ)
    (hR : ∀ i ∈ R, i < k ∧ rs x c (g i) ∈ Av (fun i => rs x c (g i)) i) : ∃ k', k' + R.card = k ∧ Comp (rs x c f) k' := by
  obtain ⟨g', k', h1, h2, h3⟩ := prune _ k (rs_Ch x c hC) R hR
  exact ⟨k', h2, g', h1, h3 (rs_Av x c hf)⟩

def Min (f : Fn) (g : ℕ → Fn) (k : ℕ) : Prop := Ch g k ∧ f ∈ Av g k ∧ ∀ k', k' < k → ¬ Comp f k'

theorem min_exists {f : Fn} {k : ℕ} (h : Comp f k) : ∃ k0, k0 ≤ k ∧ ∃ g, Min f g k0 := by
  classical
  have hex : ∃ k, Comp f k := ⟨k, h⟩
  obtain ⟨g, h1, h2⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, Nat.find_min' hex h, g, h1, h2, fun k' hk' => Nat.find_min hex hk'⟩

theorem min_irr {f : Fn} {g : ℕ → Fn} {k : ℕ} (h : Min f g k) {j : ℕ} (hj : j < k) : g j ∉ Av g j := by
  intro hm
  obtain ⟨g', k', h1, h2, h3⟩ := prune g k h.1 {j} (by intro i hi; rw [Finset.mem_singleton.1 hi]; exact ⟨hj, hm⟩)
  simp at h2
  exact h.2.2 k' (by omega) ⟨g', h1, h3 h.2.1⟩

theorem AvE_sub {g : ℕ → Fn} {j i : ℕ} {u : Fn} (h : u ∈ Av g j) : u ∈ AvE g j i ∨ ∃ s, u = sg (g i) s := by
  rcases h with hc | hl | ⟨l, hl, s, rfl⟩
  · exact Or.inl (Or.inl hc)
  · exact Or.inl (Or.inr (Or.inl hl))
  · by_cases e : l = i
    · exact Or.inr ⟨s, by rw [e]⟩
    · exact Or.inl (Or.inr (Or.inr ⟨l, hl, e, s, rfl⟩))

theorem reader {f : Fn} {g : ℕ → Fn} {k : ℕ} (h : Min f g k) {i : ℕ} (hi : i < k) (hf : ∀ s, f ≠ sg (g i) s) :
    ∃ j, i < j ∧ j < k ∧ ∀ a ∈ AvE g j i, ∀ b ∈ AvE g j i, g j ≠ An a b := by
  by_contra hno
  push Not at hno
  let g' : ℕ → Fn := fun m => if m < i then g m else g (m + 1)
  have conv : ∀ m u, u ∈ AvE g (m + 1) i → i ≤ m → u ∈ Av g' m := by
    rintro m u (hc | hl | ⟨l, hl, hne, s, rfl⟩) hm
    · exact Or.inl hc
    · exact Or.inr (Or.inl hl)
    · by_cases hli : l < i
      · have : g' l = g l := by simp only [g', if_pos hli]
        rw [← this]; exact Av_gate _ _ _ (by omega) _
      · have : g' (l - 1) = g l := by simp only [g']; rw [if_neg (by omega)]; congr 1; omega
        rw [← this]; exact Av_gate _ _ _ (by omega) _
  refine h.2.2 (k - 1) (by omega) ⟨g', ?_, ?_⟩
  · intro m hm
    by_cases hmi : m < i
    · obtain ⟨a, ha, b, hb, hab⟩ := h.1 m (by omega)
      have e : ∀ j, j < m → g j = g' j := fun j hj => by simp only [g']; rw [if_pos (by omega)]
      exact ⟨a, Av_congr e ha, b, Av_congr e hb, by simp only [g', if_pos hmi]; exact hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hno (m + 1) (by omega) (by omega)
      exact ⟨a, conv m a ha (by omega), b, conv m b hb (by omega), by simp only [g', if_neg hmi]; exact hab⟩
  · rcases AvE_sub (i := i) h.2.1 with hu | ⟨s, hs⟩
    · have := conv (k - 1) f (by rwa [show k - 1 + 1 = k by omega]) (by omega)
      exact this
    · exact absurd hs (hf s)

theorem uses {f : Fn} {g : ℕ → Fn} {k : ℕ} (h : Min f g k) {i j : ℕ} (hj : j < k) (hno : ∀ a ∈ AvE g j i, ∀ b ∈ AvE g j i, g j ≠ An a b) :
    ∃ s b, b ∈ Av g j ∧ g j = An (sg (g i) s) b := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.1 j hj
  rcases AvE_sub (i := i) ha with h1 | ⟨s, rfl⟩
  · rcases AvE_sub (i := i) hb with h2 | ⟨s, rfl⟩
    · exact absurd hab (hno a h1 b h2)
    · exact ⟨s, a, ha, by rw [hab, An_comm]⟩
  · exact ⟨s, b, hb, hab⟩

theorem red_const {g : ℕ → Fn} {i : ℕ} (d : Bool) {b : Fn} (hb : b ∈ Av g i) : An (con d) b ∈ Av g i := by
  cases d
  · have : An (con false) b = con false := by funext v; simp [An, con]
    rw [this]; exact Av_con _ _ _
  · have : An (con true) b = b := by funext v; simp [An, con]
    rw [this]; exact hb

theorem red_reader {g : ℕ → Fn} {i j : ℕ} {x : Fin 5} {c d : Bool} (hd : rs x c (g i) = con d) {s : Bool} {b : Fn} (hb : b ∈ Av g j)
    (hg : g j = An (sg (g i) s) b) : rs x c (g j) ∈ Av (fun i => rs x c (g i)) j := by
  rw [hg, rs_An, rs_sg, hd, sg_con]
  exact red_const _ (rs_Av x c hb)

def indep (u : Fn) (x : Fin 5) : Prop := rs x true u = rs x false u

theorem indep_An {a b : Fn} {x : Fin 5} (ha : indep a x) (hb : indep b x) : indep (An a b) x := by
  unfold indep at *; rw [rs_An, rs_An, ha, hb]
theorem indep_sg {a : Fn} {x : Fin 5} (ha : indep a x) (s : Bool) : indep (sg a s) x := by
  unfold indep at *; rw [rs_sg, rs_sg, ha]
theorem indep_lit {i x : Fin 5} (h : i ≠ x) (s : Bool) : indep (lit i s) x := by
  unfold indep; rw [rs_lit_ne h, rs_lit_ne h]
theorem indep_con (c : Bool) (x : Fin 5) : indep (con c) x := rfl

theorem rs_indep {u : Fn} {x : Fin 5} (h : indep u x) (c : Bool) : rs x c u = u := by
  funext v
  have h1 : ∀ c, rs x c u v = rs x (v x) u v := by
    intro c
    have := congrFun h v
    cases c <;> cases hv : v x <;> simp_all
  rw [h1 c]
  simp [rs, Function.update_eq_self]

theorem R1 {f : Fn} {g : ℕ → Fn} {k : ℕ} (h : Min f g k) (x : Fin 5) (hdep : ¬ indep f x) (hlit : ∀ s, f ≠ lit x s) :
    ∃ c, ((∃ k', k' + 2 = k ∧ Comp (rs x c f) k') ∨ ∃ d, rs x c f = con d) ∧ ∃ k', k' + 1 = k ∧ Comp (rs x (!c) f) k' := by
  classical
  have avdep : ∀ j u, (∀ i, i < j → indep (g i) x) → u ∈ Av g j → indep u x ∨ ∃ s, u = lit x s := by
    rintro j u hj (⟨c, rfl⟩ | ⟨i, s, rfl⟩ | ⟨l, hl, s, rfl⟩)
    · exact Or.inl (indep_con _ _)
    · by_cases hi : i = x
      · exact Or.inr ⟨s, by rw [hi]⟩
      · exact Or.inl (indep_lit hi s)
    · exact Or.inl (indep_sg (hj l hl) s)
  have hex : ∃ i, i < k ∧ ¬ indep (g i) x := by
    by_contra hno
    push Not at hno
    rcases avdep k f hno h.2.1 with h1 | ⟨s, hs⟩
    · exact hdep h1
    · exact hlit s hs
  obtain ⟨hik, hid⟩ := Nat.find_spec hex
  have hmin : ∀ j, j < Nat.find hex → indep (g j) x := by
    intro j hj
    by_contra hc
    exact Nat.find_min hex hj ⟨by omega, hc⟩
  set i := Nat.find hex
  obtain ⟨s, b, hb, hg⟩ : ∃ s b, b ∈ Av g i ∧ g i = An (lit x s) b := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.1 i hik
    rcases avdep i a hmin ha with h1 | ⟨s, rfl⟩
    · rcases avdep i b hmin hb with h2 | ⟨s, rfl⟩
      · exact absurd (hab ▸ indep_An h1 h2) hid
      · exact ⟨s, a, ha, by rw [hab, An_comm]⟩
    · exact ⟨s, b, hb, hab⟩
  have z : rs x s (g i) = con false := by
    rw [hg, rs_An, rs_lit_eq]; funext v; simp [An, con]
  have zr : rs x s (g i) ∈ Av (fun i => rs x s (g i)) i := by rw [z]; exact Av_con _ _ _
  refine ⟨s, ?_, ?_⟩
  · by_cases hout : ∃ t, f = sg (g i) t
    · obtain ⟨t, rfl⟩ := hout
      exact Or.inr ⟨_, by rw [rs_sg, z, sg_con]⟩
    · push Not at hout
      obtain ⟨j, hij, hjk, hno⟩ := reader h hik hout
      obtain ⟨t, b', hb', hg'⟩ := uses h hjk hno
      obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x s {i, j} (by
        intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact ⟨hik, zr⟩
        · rw [Finset.mem_singleton.1 hl]
          exact ⟨hjk, red_reader z hb' hg'⟩)
      rw [Finset.card_pair (by omega)] at h1
      exact Or.inl ⟨k', h1, h2⟩
  · obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x (!s) {i} (by
      intro j hj
      rw [Finset.mem_singleton.1 hj]
      refine ⟨hik, ?_⟩
      rw [hg, rs_An, rs_lit_eq]
      exact red_const _ (rs_Av x _ hb))
    exact ⟨k', by simpa using h1, h2⟩

def AvX (g : ℕ → Fn) (k : ℕ) (x : Fin 5) : Set Fn := {h | (∃ c, h = con c) ∨ (∃ i s, i ≠ x ∧ h = lit i s) ∨ ∃ j, j < k ∧ ∃ s, h = sg (g j) s}

def Q (f : Fn) (k : ℕ) (x : Fin 5) (s : Bool) (y : Fin 5) (t : Bool) : Prop :=
  (∃ k', k' + 2 = k ∧ Comp (rs x (s) f) k') ∧ (∃ k', k' + 1 = k ∧ Comp (rs x (!s) f) k') ∧
  (¬ indep (rs y t f) x → ((∃ k', k' + 4 = k ∧ Comp (rs x s f) k') ∧ ∃ k', k' + 2 = k ∧ Comp (rs x (!s) f) k') ∨
    ((∃ k', k' + 3 = k ∧ Comp (rs x s f) k') ∧ ∃ k', k' + 3 = k ∧ Comp (rs x (!s) f) k'))

theorem first {f : Fn} {g : ℕ → Fn} {k : ℕ} (h : Min f g k) (x y : Fin 5) (s t : Bool) (hxy : x ≠ y) (hk : 0 < k)
    (hg0 : g 0 = An (lit x s) (lit y t)) (hcon : ∀ c d, rs x c f ≠ con d) : Q f k x s y t := by
  classical
  have notsg : ∀ (i : ℕ) (c d : Bool), rs x c (g i) = con d → ∀ e, f ≠ sg (g i) e := by
    intro i c d hd e he
    exact hcon c (xor d e) (by rw [he, rs_sg, hd, sg_con])
  have z0 : rs x s (g 0) = con false := by
    rw [hg0, rs_An, rs_lit_eq]; funext v; simp [An, con]
  have zr0 : rs x s (g 0) ∈ Av (fun i => rs x s (g i)) 0 := by rw [z0]; exact Av_con _ _ _
  obtain ⟨r, hr0, hrk, hrno⟩ := reader h hk (notsg 0 s false z0)
  obtain ⟨e, br, hbr, hgr⟩ := uses h hrk hrno
  have zr : rs x s (g r) ∈ Av (fun i => rs x s (g i)) r := red_reader z0 hbr hgr
  have z1 : rs x (!s) (g 0) ∈ Av (fun i => rs x (!s) (g i)) 0 := by
    rw [hg0, rs_An, rs_lit_eq]
    exact red_const _ (rs_Av (g := g) (k := 0) x (!s) (Av_lit g 0 y t))
  refine ⟨?_, ?_, fun hdep => ?_⟩
  rotate_left
  · obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x (!s) {0} (by
      intro l hl
      rw [Finset.mem_singleton.1 hl]; exact ⟨hk, z1⟩)
    exact ⟨k', by simpa using h1, h2⟩
  rotate_left
  · obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x s {0, r} (by
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact ⟨hk, zr0⟩
      · rw [Finset.mem_singleton.1 hl]; exact ⟨hrk, zr⟩)
    rw [Finset.card_pair (by omega)] at h1
    exact ⟨k', h1, h2⟩
  ·
    obtain ⟨j, hj0, hjk, hjno⟩ : ∃ j, 0 < j ∧ j < k ∧ ∀ a ∈ AvX g j x, ∀ b ∈ AvX g j x, g j ≠ An a b := by
      by_contra hno
      push Not at hno
      have avx : ∀ j u, (∀ i, i < j → indep (rs y t (g i)) x) → u ∈ AvX g j x → indep (rs y t u) x := by
        rintro j u hj (⟨c, rfl⟩ | ⟨i, s', hi, rfl⟩ | ⟨l, hl, s', rfl⟩)
        · exact indep_con _ _
        · by_cases hiy : i = y
          · subst hiy; rw [rs_lit_eq]; exact indep_con _ _
          · rw [rs_lit_ne hiy]; exact indep_lit hi _
        · rw [rs_sg]; exact indep_sg (hj l hl) _
      have all : ∀ n j, j < n → j < k → indep (rs y t (g j)) x := by
        intro n
        induction n with
        | zero => intro j hj; omega
        | succ n ih =>
          intro j hjn hjk
          rcases Nat.eq_zero_or_pos j with rfl | hp
          · rw [hg0, rs_An, rs_lit_eq]
            have : An (rs y t (lit x s)) (con (xor t t)) = con false := by funext v; simp [An, con]
            rw [this]; exact indep_con _ _
          · obtain ⟨a, ha, b, hb, hab⟩ := hno j hp hjk
            rw [hab, rs_An]
            exact indep_An (avx j a (fun i hi => ih i (by omega) (by omega)) ha) (avx j b (fun i hi => ih i (by omega) (by omega)) hb)
      apply hdep
      rcases h.2.1 with hc | ⟨i, s', rfl⟩ | hg
      · exact avx k f (fun i hi => all (i + 1) i (by omega) hi) (Or.inl hc)
      · by_cases hi : i = x
        · subst hi
          exact absurd (rs_lit_eq i true s') (hcon true _)
        · exact avx k _ (fun i hi => all (i + 1) i (by omega) hi) (Or.inr (Or.inl ⟨i, s', hi, rfl⟩))
      · exact avx k f (fun i hi => all (i + 1) i (by omega) hi) (Or.inr (Or.inr hg))
    obtain ⟨s', b, hb, hgj⟩ : ∃ s' b, b ∈ Av g j ∧ g j = An (lit x s') b := by
      have sub : ∀ u, u ∈ Av g j → u ∈ AvX g j x ∨ ∃ s', u = lit x s' := by
        rintro u (hc | ⟨i, s', rfl⟩ | hg)
        · exact Or.inl (Or.inl hc)
        · by_cases hi : i = x
          · exact Or.inr ⟨s', by rw [hi]⟩
          · exact Or.inl (Or.inr (Or.inl ⟨i, s', hi, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr hg))
      obtain ⟨a, ha, b, hb, hab⟩ := h.1 j hjk
      rcases sub a ha with h1 | ⟨s', rfl⟩
      · rcases sub b hb with h2 | ⟨s', rfl⟩
        · exact absurd hab (hjno a h1 b h2)
        · exact ⟨s', a, ha, by rw [hab, An_comm]⟩
      · exact ⟨s', b, hb, hab⟩
    have hrj : r ≠ j := by
      rintro rfl
      have hb0 : ∃ e, b = sg (g 0) e := by
        rcases AvE_sub (i := 0) hb with h1 | h1
        · exact absurd hgj (hrno _ (Or.inr (Or.inl ⟨x, s', rfl⟩)) _ h1)
        · exact h1
      obtain ⟨e', rfl⟩ := hb0
      have hgr' : g r = An (lit x s') (sg (An (lit x s) (lit y t)) e') := by rw [hgj, hg0]
      have irr := min_irr h hrk
      by_cases hs : s' = s
      · subst hs
        cases e'
        · apply irr
          have : g r = sg (g 0) false := by rw [hgr', hg0]; funext v; simp [An, sg, lit]
          rw [this]; exact Av_gate _ _ _ hr0 _
        · refine hrno (lit x s') (Or.inr (Or.inl ⟨x, s', rfl⟩)) (lit y (!t)) (Or.inr (Or.inl ⟨y, _, rfl⟩)) ?_
          rw [hgr']; funext v
          simp only [An, sg, lit]
          cases v x <;> cases v y <;> cases s' <;> cases t <;> rfl
      · have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
        subst hs'
        cases e'
        · apply irr
          have : g r = con false := by
            rw [hgr']; funext v; simp only [An, sg, lit, con]
            cases v x <;> cases v y <;> cases s <;> cases t <;> rfl
          rw [this]; exact Av_con _ _ _
        · apply irr
          have : g r = lit x (!s) := by
            rw [hgr']; funext v; simp only [An, sg, lit]
            cases v x <;> cases v y <;> cases s <;> cases t <;> rfl
          rw [this]; exact Av_lit _ _ _ _
    by_cases hs : s' = s
    ·
      subst hs
      left
      have more : ∃ k', k' + 2 = k ∧ Comp (rs x (!s') f) k' := by
        obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x (!s') {0, j} (by
          intro l hl
          rcases Finset.mem_insert.1 hl with rfl | hl
          · exact ⟨hk, z1⟩
          · rw [Finset.mem_singleton.1 hl]
            refine ⟨hjk, ?_⟩
            rw [hgj, rs_An, rs_lit_eq]
            exact red_const _ (rs_Av x (!s') hb))
        rw [Finset.card_pair (by omega)] at h1
        exact ⟨k', h1, h2⟩
      refine ⟨?_, more⟩
      have zj : rs x s' (g j) = con false := by
        rw [hgj, rs_An, rs_lit_eq]; funext v; simp [An, con]
      have zrj : rs x s' (g j) ∈ Av (fun i => rs x s' (g i)) j := by rw [zj]; exact Av_con _ _ _
      obtain ⟨q, hq0, hqk, hqno⟩ := reader h hjk (notsg j s' false zj)
      obtain ⟨e2, bq, hbq, hgq⟩ := uses h hqk hqno
      have zq : rs x s' (g q) ∈ Av (fun i => rs x s' (g i)) q := red_reader zj hbq hgq
      by_cases hqr : q = r
      · subst hqr
        have hb0 : ∃ e, bq = sg (g 0) e := by
          rcases AvE_sub (i := 0) hbq with h1 | h1
          · exact absurd hgq (hrno _ (Or.inr (Or.inr ⟨j, hq0, by omega, e2, rfl⟩)) _ h1)
          · exact h1
        obtain ⟨e3, rfl⟩ := hb0
        have zc : ∃ d, rs x s' (g q) = con d := by
          exact ⟨(xor false e2) && (xor false e3), by rw [hgq, rs_An, rs_sg, rs_sg, zj, z0]; rfl⟩
        obtain ⟨d, zc⟩ := zc
        obtain ⟨p, hp0, hpk, hpno⟩ := reader h hqk (notsg q s' d zc)
        obtain ⟨e4, bp, hbp, hgp⟩ := uses h hpk hpno
        obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x s' {0, j, q, p} (by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact ⟨hk, zr0⟩
          · exact ⟨hjk, zrj⟩
          · exact ⟨hqk, zq⟩
          · exact ⟨hpk, red_reader zc hbp hgp⟩)
        have hc : ({0, j, q, p} : Finset ℕ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp <;> omega
        rw [hc] at h1
        exact ⟨k', h1, h2⟩
      · obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x s' {0, j, r, q} (by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact ⟨hk, zr0⟩
          · exact ⟨hjk, zrj⟩
          · exact ⟨hrk, zr⟩
          · exact ⟨hqk, zq⟩)
        have hc : ({0, j, r, q} : Finset ℕ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp <;> omega
        rw [hc] at h1
        exact ⟨k', h1, h2⟩
    · have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
      subst hs'
      right
      constructor
      · obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x s {0, j, r} (by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨hk, zr0⟩
          · refine ⟨hjk, ?_⟩
            rw [hgj, rs_An, rs_lit_eq]
            exact red_const _ (rs_Av x s hb)
          · exact ⟨hrk, zr⟩)
        have hc : ({0, j, r} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp <;> omega
        rw [hc] at h1
        exact ⟨k', h1, h2⟩
      · have zj : rs x (!s) (g j) = con false := by
          rw [hgj, rs_An, rs_lit_eq]; funext v; simp [An, con]
        obtain ⟨q, hq0, hqk, hqno⟩ := reader h hjk (notsg j (!s) false zj)
        obtain ⟨e2, bq, hbq, hgq⟩ := uses h hqk hqno
        obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x (!s) {0, j, q} (by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl
          · refine ⟨hk, ?_⟩
            rw [hg0, rs_An, rs_lit_eq]
            exact red_const _ (rs_Av (g := g) (k := 0) x (!s) (Av_lit g 0 y t))
          · refine ⟨hjk, ?_⟩
            rw [zj]; exact Av_con _ _ _
          · exact ⟨hqk, red_reader zj hbq hgq⟩)
        have hc : ({0, j, q} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp <;> omega
        rw [hc] at h1
        exact ⟨k', h1, h2⟩

theorem R2 {f : Fn} {g : ℕ → Fn} {k : ℕ} (h : Min f g k) (hk : 0 < k) (hcon : ∀ x, ¬ indep f x → ∀ c d, rs x c f ≠ con d) :
    ∃ x y s t, x ≠ y ∧ ¬ indep f x ∧ ¬ indep f y ∧ Q f k x s y t ∧ Q f k y t x s := by
  have irr := min_irr h hk
  obtain ⟨a, ha, b, hb, hab⟩ := h.1 0 hk
  have nc : ∀ u, u ∈ Av g 0 → (∃ c, u = con c) ∨ ∃ i s, u = lit i s := by
    rintro u (hc | hl | ⟨j, hj, _⟩)
    · exact Or.inl hc
    · exact Or.inr hl
    · omega
  rcases nc a ha with ⟨c, rfl⟩ | ⟨x, s, rfl⟩
  · exact absurd (hab ▸ red_const c hb) irr
  rcases nc b hb with ⟨c, rfl⟩ | ⟨y, t, rfl⟩
  · exact absurd (by rw [hab, An_comm]; exact red_const c ha) irr
  have hxy : x ≠ y := by
    rintro rfl
    apply irr
    by_cases hst : s = t
    · subst hst
      have : g 0 = lit x s := by rw [hab]; funext v; simp [An]
      rw [this]; exact Av_lit _ _ _ _
    · have : g 0 = con false := by
        rw [hab]; funext v; simp only [An, lit, con]
        cases v x <;> cases s <;> cases t <;> simp_all
      rw [this]; exact Av_con _ _ _
  have rel : ∀ (x y : Fin 5) (s t : Bool), g 0 = An (lit x s) (lit y t) → ¬ indep f x := by
    intro x y s t hg hi
    obtain ⟨k', h1, h2⟩ := kill h.1 h.2.1 x s {0} (by
      intro l hl
      rw [Finset.mem_singleton.1 hl]
      refine ⟨hk, ?_⟩
      rw [hg, rs_An, rs_lit_eq]
      exact red_const _ (rs_Av (g := g) (k := 0) x s (Av_lit g 0 y t)))
    rw [rs_indep hi] at h2
    simp at h1
    exact h.2.2 k' (by omega) h2
  have hab' : g 0 = An (lit y t) (lit x s) := by rw [hab, An_comm]
  have hx := rel x y s t hab
  have hy := rel y x t s hab'
  exact ⟨x, y, s, t, hxy, hx, hy, first h x y s t hxy hk hab (hcon x hx), first h y x t s hxy.symm hk hab' (hcon y hy)⟩

def LB (f : Fn) (n : ℕ) : Prop := ∀ k, Comp f k → n ≤ k

def ix (v : Fin 5 → Bool) : ℕ := ∑ i : Fin 5, if v i then 2 ^ (i : ℕ) else 0
def fn (t : ℕ) : Fn := fun v => Nat.testBit t (ix v)
def Mk (x : Fin 5) : ℕ := [0xAAAAAAAA, 0xCCCCCCCC, 0xF0F0F0F0, 0xFF00FF00, 0xFFFF0000].getD x.val 0
def Nk (x : Fin 5) : ℕ := [0x55555555, 0x33333333, 0x0F0F0F0F, 0x00FF00FF, 0x0000FFFF].getD x.val 0
def rt (t : ℕ) (x : Fin 5) (c : Bool) : ℕ :=
  if c then (t &&& Mk x) ||| ((t &&& Mk x) >>> (2 ^ x.val)) else (t &&& Nk x) ||| ((t &&& Nk x) <<< (2 ^ x.val))

theorem tab1 : ∀ (x : Fin 5) (v : Fin 5 → Bool), Nat.testBit (Mk x) (ix v) = v x ∧ Nat.testBit (Nk x) (ix v) = !(v x) ∧
    ix (Function.update v x true) = (if v x then ix v else 2 ^ x.val + ix v) ∧ ix (Function.update v x false) = (if v x then ix v - 2 ^ x.val else ix v) ∧
    (v x = true → Nat.testBit (Mk x) (2 ^ x.val + ix v) = false ∧ 2 ^ x.val ≤ ix v ∧ Nat.testBit (Nk x) (ix v - 2 ^ x.val) = true) ∧
    (v x = false → Nat.testBit (Mk x) (2 ^ x.val + ix v) = true ∧ (2 ^ x.val ≤ ix v → Nat.testBit (Nk x) (ix v - 2 ^ x.val) = false)) := by decide +kernel

theorem rs_fn (t : ℕ) (x : Fin 5) (c : Bool) : rs x c (fn t) = fn (rt t x c) := by
  funext v
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tab1 x v
  cases c
  · simp only [rs, fn, rt, Bool.false_eq_true, if_false]
    rw [h4, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, h2]
    cases hv : v x
    · rw [if_neg (by simp)]
      by_cases hle : 2 ^ x.val ≤ ix v
      · simp [(h6 hv).2 hle]
      · simp [hle]
    · rw [if_pos rfl]
      simp [(h5 hv).2.1, (h5 hv).2.2]
  · simp only [rs, fn, rt, if_true]
    rw [h3, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, h1]
    cases hv : v x
    · rw [if_neg (by simp)]; simp [(h6 hv).1]
    · rw [if_pos rfl]; simp [(h5 hv).1]

def pt (j : ℕ) : Fin 5 → Bool := fun i => Nat.testBit j i.val
theorem ix_pt : ∀ j : Fin 32, ix (pt j.val) = j.val := by decide +kernel

def df (a b : ℕ) : Bool := (List.range 32).any fun j => Nat.testBit a j != Nat.testBit b j
theorem df_ne {a b : ℕ} (h : df a b = true) : fn a ≠ fn b := by
  intro e
  obtain ⟨j, hj, hd⟩ := List.any_eq_true.1 h
  have hj := List.mem_range.1 hj
  have := congrFun e (pt j)
  simp only [fn] at this
  rw [ix_pt ⟨j, hj⟩] at this
  simp [this] at hd

def full : ℕ := 0xFFFFFFFF
theorem con_fn : ∀ c : Bool, con c = fn (if c then full else 0) := by
  intro c; funext v
  revert c v; decide +kernel
def lt5 (i : Fin 5) (s : Bool) : ℕ := if s then Nk i else Mk i
theorem lit_fn : ∀ (i : Fin 5) (s : Bool), lit i s = fn (lt5 i s) := by
  intro i s; funext v
  revert i s v; decide +kernel

def dp (t : ℕ) (x : Fin 5) : Bool := df (rt t x true) (rt t x false)
theorem dp_true {t : ℕ} {x : Fin 5} (h : dp t x = true) : ¬ indep (fn t) x := by
  unfold indep; rw [rs_fn, rs_fn]; exact df_ne h
theorem dp_false {t : ℕ} {x : Fin 5} (h : rt t x true = rt t x false) : indep (fn t) x := by
  unfold indep; rw [rs_fn, rs_fn, h]

def nc (a : ℕ) : Bool := df a 0 && df a full
theorem nc_con {a : ℕ} (h : nc a = true) (d : Bool) : fn a ≠ con d := by
  rw [con_fn]
  simp only [nc, Bool.and_eq_true] at h
  cases d
  · exact df_ne h.1
  · exact df_ne h.2

def lk (T : List (ℕ × ℕ)) (t : ℕ) : ℕ := match T.find? (fun p => p.1 == t) with | some p => p.2 | none => 0
theorem lk_LB {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, LB (fn p.1) p.2) (t : ℕ) : LB (fn t) (lk T t) := by
  unfold lk
  split
  · rename_i p hp
    have h1 := List.find?_some hp
    have h2 := List.mem_of_find?_eq_some hp
    have : p.1 = t := by simpa using h1
    rw [← this]; exact hT p h2
  · exact fun k _ => Nat.zero_le k

def nl (t : ℕ) : Bool := nc t && (List.finRange 5).all fun i => df t (lt5 i true) && df t (lt5 i false)
theorem nl_lit {t : ℕ} (h : nl t = true) (i : Fin 5) (s : Bool) : fn t ≠ lit i s := by
  simp only [nl, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 i (List.mem_finRange i)
  rw [lit_fn]
  cases s
  · exact df_ne this.2
  · exact df_ne this.1
theorem nl_pos {t : ℕ} (h : nl t = true) {g : ℕ → Fn} {k : ℕ} (hm : fn t ∈ Av g k) : 0 < k := by
  rcases hm with ⟨c, hc⟩ | ⟨i, s, hs⟩ | ⟨j, hj, _⟩
  · simp only [nl, Bool.and_eq_true] at h
    exact absurd hc (nc_con h.1 c)
  · exact absurd hs (nl_lit h i s)
  · omega

def ok1 (T : List (ℕ × ℕ)) (t k : ℕ) (x : Fin 5) : Bool :=
  dp t x && nl t && [true, false].all fun c =>
    decide (k ≤ max (if nc (rt t x c) then lk T (rt t x c) + 2 else 0) (lk T (rt t x (!c)) + 1))

def vl (T : List (ℕ × ℕ)) (t : ℕ) (x : Fin 5) (s : Bool) (y : Fin 5) (b : Bool) : ℕ :=
  if dp (rt t y b) x then min (max (lk T (rt t x s) + 4) (lk T (rt t x (!s)) + 2)) (max (lk T (rt t x s)) (lk T (rt t x (!s))) + 3) else max (lk T (rt t x s) + 2) (lk T (rt t x (!s)) + 1)

def ok2 (T : List (ℕ × ℕ)) (t k : ℕ) : Bool :=
  nl t && (List.finRange 5).all fun x => (rt t x true == rt t x false) ||
    ([true, false].all fun c => nc (rt t x c)) && (List.finRange 5).all fun y => x == y || (rt t y true == rt t y false) ||
      [true, false].all fun s => [true, false].all fun b => decide (k ≤ max (vl T t x s y b) (vl T t y b x s))

theorem ok1_LB {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, LB (fn p.1) p.2) {t k : ℕ} {x : Fin 5} (h : ok1 T t k x = true) : LB (fn t) k := by
  intro l hl
  obtain ⟨l0, hl0, g, hm⟩ := min_exists hl
  simp only [ok1, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨c, hc⟩ := R1 hm x (dp_true h1) (fun s => nl_lit h2 x s)
  have hcc := of_decide_eq_true (h3 c (by cases c <;> simp))
  obtain ⟨hc1, k2, e2, hk2⟩ := hc
  rw [rs_fn] at hk2
  have b2 := lk_LB hT _ _ hk2
  rcases hc1 with ⟨k', e, hk'⟩ | ⟨d, hd⟩
  · rw [rs_fn] at hk'
    have b1 := lk_LB hT _ _ hk'
    refine le_trans (le_trans hcc (max_le ?_ ?_)) hl0
    · split <;> omega
    · omega
  · rw [rs_fn] at hd
    rw [if_neg (fun hn => nc_con hn d hd)] at hcc
    refine le_trans (le_trans hcc (max_le ?_ ?_)) hl0 <;> omega

theorem vl_le {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, LB (fn p.1) p.2) {t l : ℕ} {x y : Fin 5} {s b : Bool} (h : Q (fn t) l x s y b) : vl T t x s y b ≤ l := by
  obtain ⟨⟨k', e, hk'⟩, ⟨k1, e1, hk1⟩, h2⟩ := h
  rw [rs_fn] at hk' hk1
  have b1 := lk_LB hT _ _ hk'
  have b2 := lk_LB hT _ _ hk1
  unfold vl
  split
  · rename_i hd
    rw [rs_fn] at h2
    rcases h2 (dp_true hd) with ⟨⟨k2, e2, hk2⟩, k3, e3, hk3⟩ | ⟨⟨k2, e2, hk2⟩, k3, e3, hk3⟩
    · rw [rs_fn] at hk2 hk3
      have := lk_LB hT _ _ hk2
      have := lk_LB hT _ _ hk3
      exact (min_le_left _ _).trans (max_le (by omega) (by omega))
    · rw [rs_fn] at hk2 hk3
      have := lk_LB hT _ _ hk2
      have := lk_LB hT _ _ hk3
      exact (min_le_right _ _).trans (by omega)
  · exact max_le (by omega) (by omega)

theorem ok2_LB {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, LB (fn p.1) p.2) {t k : ℕ} (h : ok2 T t k = true) : LB (fn t) k := by
  intro l hl
  obtain ⟨l0, hl0, g, hm⟩ := min_exists hl
  simp only [ok2, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hpos := nl_pos h1 hm.2.1
  have rel : ∀ x, ¬ indep (fn t) x → (∀ c ∈ [true, false], nc (rt t x c) = true) ∧ ∀ y ∈ List.finRange 5, (x = y ∨ rt t y true = rt t y false) ∨
      ∀ s ∈ [true, false], ∀ b ∈ [true, false], decide (k ≤ max (vl T t x s y b) (vl T t y b x s)) = true := by
    intro x hx
    rcases h2 x (List.mem_finRange x) with he | he
    · exact absurd (dp_false he) hx
    · exact he
  obtain ⟨x, y, s, b, hxy, hx, hy, q1, q2⟩ := R2 hm hpos (by
    intro x hx c d
    rw [rs_fn]
    exact nc_con ((rel x hx).1 c (by cases c <;> simp)) d)
  rcases (rel x hx).2 y (List.mem_finRange y) with (he | he) | he
  · exact absurd he hxy
  · exact absurd (dp_false he) hy
  · have hb := of_decide_eq_true (he s (by cases s <;> simp) b (by cases b <;> simp))
    have v1 := vl_le hT q1
    have v2 := vl_le hT q2
    have := max_le v1 v2
    omega

def okr (T : List (ℕ × ℕ)) (e : ℕ × ℕ × ℕ) : Bool :=
  if e.2.2 = 7 then decide (e.2.1 ≤ 1) && nl e.1 else if e.2.2 = 6 then ok2 T e.1 e.2.1 else ok1 T e.1 e.2.1 (Fin.ofNat 5 e.2.2)

theorem okr_LB {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, LB (fn p.1) p.2) {e : ℕ × ℕ × ℕ} (h : okr T e = true) : LB (fn e.1) e.2.1 := by
  unfold okr at h
  split at h
  · rw [Bool.and_eq_true] at h
    rintro l ⟨g, _, hm⟩
    have := nl_pos h.2 hm
    have := of_decide_eq_true h.1
    omega
  · split at h
    · exact ok2_LB hT h
    · exact ok1_LB hT h

def chk : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | e :: es, T => okr T e && chk es ((e.1, e.2.1) :: T)

theorem chk_LB : ∀ (es : List (ℕ × ℕ × ℕ)) (T : List (ℕ × ℕ)), (∀ p ∈ T, LB (fn p.1) p.2) → chk es T = true → ∀ e ∈ es, LB (fn e.1) e.2.1 := by
  intro es
  induction es with
  | nil => intro T _ _ e he; simp at he
  | cons a es ih =>
    intro T hT h e he
    rw [chk, Bool.and_eq_true] at h
    have ha := okr_LB hT h.1
    rcases List.mem_cons.1 he with rfl | he
    · exact ha
    · refine ih _ ?_ h.2 e he
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ha
      · exact hT p hp

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) : (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def isN (g : Gate) : Bool := match g.op with | .not => true | _ => false

def UniformFirst (g : ℕ → Fn) : Prop :=
  g 0 ∈ Av g 0 ∨ ∃ x y s, g 0 = An (lit x s) (lit y s)

theorem uniform_transfer {g h : ℕ → Fn} (e : g 0 = h 0) (hu : UniformFirst g) :
    UniformFirst h := by
  rcases hu with hu | ⟨x, y, s, hs⟩
  · exact Or.inl (e ▸ Av_congr (fun j hj => False.elim (Nat.not_lt_zero j hj)) hu)
  · exact Or.inr ⟨x, y, s, e.symm.trans hs⟩

theorem rawFn (p : ℕ) :
    (∃ i, (fun x : Fin 5 → Bool => (List.ofFn x).getD p false) = lit i false) ∨
    (fun x : Fin 5 → Bool => (List.ofFn x).getD p false) = con false := by
  by_cases hp : p < 5
  · exact Or.inl ⟨⟨p, hp⟩, by
      funext x
      rw [getD_ofFn x p hp]
      simp [lit]⟩
  · right
    funext x
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
    rfl

theorem uniform_raw (g : ℕ → Fn) (p q : ℕ) (s : Bool)
    (h : g 0 = An (sg (fun x : Fin 5 → Bool => (List.ofFn x).getD p false) s)
                  (sg (fun x : Fin 5 → Bool => (List.ofFn x).getD q false) s)) :
    UniformFirst g := by
  rcases rawFn p with ⟨u, hu⟩ | hu <;> rcases rawFn q with ⟨v, hv⟩ | hv
  · exact Or.inr ⟨u, v, s, by
      rw [hu, hv] at h
      simpa only [sg_lit, Bool.false_xor] using h⟩
  · left
    rw [h, An_comm, hv, sg_con, hu]
    exact red_const _ (Av_sg (Av_lit _ _ _ _) s)
  · left
    rw [h, hu, sg_con, hv]
    exact red_const _ (Av_sg (Av_lit _ _ _ _) s)
  · left
    rw [h, hu, hv, sg_con]
    exact red_const _ (Av_sg (Av_con _ _ _) s)

theorem chain (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ∃ g k, Ch g k ∧ k + gs.countP isN ≤ gs.length ∧
      (k = gs.length → 0 < k → UniformFirst g) ∧ ∀ w, (fun x : Fin 5 → Bool => ((⟨gs, 0⟩ : Circuit).wires (List.ofFn x)).getD w false) ∈ Av g k := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => con false, 0, fun i hi => absurd hi (by omega), by simp, fun _ hk => False.elim (Nat.not_lt_zero 0 hk), fun w => ?_⟩
    by_cases hw : w < 5
    · have : (fun x : Fin 5 → Bool => ((⟨[], 0⟩ : Circuit).wires (List.ofFn x)).getD w false) = lit ⟨w, hw⟩ false := by
        funext x
        show (List.ofFn x).getD w false = xor (x ⟨w, hw⟩) false
        rw [getD_ofFn x w hw, Bool.xor_false]
      rw [this]; exact Av_lit _ _ _ _
    · have : (fun x : Fin 5 → Bool => ((⟨[], 0⟩ : Circuit).wires (List.ofFn x)).getD w false) = con false := by
        funext x
        show (List.ofFn x).getD w false = false
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl
      rw [this]; exact Av_con _ _ _
  | append_singleton gs a ih =>
    obtain ⟨g, k, h1, h2, hfirst, h3⟩ := ih fun u hu => hg u (by simp [hu])
    obtain ⟨hop, hlen⟩ := hg a (by simp)
    set W : (Fin 5 → Bool) → List Bool := fun x => (⟨gs, 0⟩ : Circuit).wires (List.ofFn x) with hW
    have hWl : ∀ x, (W x).length = 5 + gs.length := by
      intro x
      have : ∀ (l : List Gate) (w : List Bool), (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length = w.length + l.length := by
        intro l
        induction l with
        | nil => intro w; rfl
        | cons c l ih => intro w; rw [List.foldl_cons, ih]; simp; omega
      have := this gs (List.ofFn x)
      simpa [hW, Circuit.wires] using this
    have hW' : ∀ x, (⟨gs ++ [a], 0⟩ : Circuit).wires (List.ofFn x) = W x ++ [a.op.eval (a.inputs.map fun i => (W x).getD i false)] := by
      intro x; simp [Circuit.wires, hW]

    obtain ⟨g', k', c1, c2, cfirst, c3, c4⟩ : ∃ g' k', Ch g' k' ∧ Av g k ⊆ Av g' k' ∧ (k' = gs.length + 1 → UniformFirst g') ∧ k' + (if isN a then 1 else 0) ≤ k + 1 ∧ (fun x => a.op.eval (a.inputs.map fun i => (W x).getD i false)) ∈ Av g' k' := by
      have two : ∀ p q : ℕ, ∀ s e : Bool, isN a = false → (fun x => a.op.eval (a.inputs.map fun i => (W x).getD i false)) = sg (An (sg (fun x => (W x).getD p false) s) (sg (fun x => (W x).getD q false) s)) e →
          ∃ g' k', Ch g' k' ∧ Av g k ⊆ Av g' k' ∧ (k' = gs.length + 1 → UniformFirst g') ∧ k' + (if isN a then 1 else 0) ≤ k + 1 ∧ (fun x => a.op.eval (a.inputs.map fun i => (W x).getD i false)) ∈ Av g' k' := by
        intro p q s e hn he
        let g2 : ℕ → Fn := fun i => if i < k then g i else An (sg (fun x => (W x).getD p false) s) (sg (fun x => (W x).getD q false) s)
        have e2 : ∀ j, j < k → g j = g2 j := fun j hj => by simp only [g2, if_pos hj]
        refine ⟨g2, k + 1, ?_, (Av_congr e2).trans (Av_mono (by omega)), ?_, by rw [hn]; exact le_refl _, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · obtain ⟨u, hu, v, hv, huv⟩ := h1 i h
            have e' : ∀ j, j < i → g j = g2 j := fun j hj => e2 j (by omega)
            exact ⟨u, Av_congr e' hu, v, Av_congr e' hv, by rw [← e2 i h]; exact huv⟩
          · exact ⟨_, Av_congr e2 (Av_sg (h3 p) s), _, Av_congr e2 (Av_sg (h3 q) s), if_neg (Nat.lt_irrefl _)⟩
        · intro hk
          by_cases hpos : 0 < k
          · exact uniform_transfer (e2 0 hpos) (hfirst (by omega) hpos)
          · have hk0 : k = 0 := by omega
            have hempty : gs = [] := List.length_eq_zero_iff.mp (by omega : gs.length = 0)
            apply uniform_raw g2 p q s
            simp [g2, hW, hk0, hempty, Circuit.wires]
        · rw [he]
          have : An (sg (fun x => (W x).getD p false) s) (sg (fun x => (W x).getD q false) s) = g2 k := (if_neg (Nat.lt_irrefl k)).symm
          rw [this]; exact Av_gate _ _ _ (by omega) _
      have one : (fun x => a.op.eval (a.inputs.map fun i => (W x).getD i false)) ∈ Av g k →
          ∃ g' k', Ch g' k' ∧ Av g k ⊆ Av g' k' ∧ (k' = gs.length + 1 → UniformFirst g') ∧ k' + (if isN a then 1 else 0) ≤ k + 1 ∧ (fun x => a.op.eval (a.inputs.map fun i => (W x).getD i false)) ∈ Av g' k' :=
        fun h => ⟨g, k, h1, fun _ h => h, fun hk => False.elim (by omega), by split <;> omega, h⟩
      obtain ⟨op, I⟩ := a
      simp only at hop hlen
      rcases hop with rfl | rfl | rfl
      · match I, hlen with
        | [], _ => exact one (Or.inl ⟨true, by funext x; simp [GateOp.eval, con]⟩)
        | [p], _ =>
          refine one ?_
          have := h3 p
          convert this using 1
          funext x; simp [GateOp.eval, hW]
        | [p, q], _ =>
          exact two p q false false rfl (by funext x; simp [GateOp.eval, sg, An])
      · match I, hlen with
        | [], _ => exact one (Or.inl ⟨false, by funext x; simp [GateOp.eval, con]⟩)
        | [p], _ =>
          refine one ?_
          have := h3 p
          convert this using 1
          funext x; simp [GateOp.eval, hW]
        | [p, q], _ =>
          refine two p q true true rfl ?_
          funext x
          simp only [GateOp.eval, sg, An, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
          cases (W x).getD p false <;> cases (W x).getD q false <;> rfl
      · match I, hlen with
        | [], _ => exact one (Or.inl ⟨true, by funext x; simp [GateOp.eval, con]⟩)
        | p :: r, _ =>
          refine one ?_
          have := Av_sg (h3 p) true
          convert this using 1
          funext x; simp [GateOp.eval, hW, sg]
    refine ⟨g', k', c1, ?_, fun hk _ => cfirst (by simpa using hk), fun w => ?_⟩
    · rw [List.countP_append, List.length_append]
      simp only [List.countP_singleton, List.length_singleton]
      split at c3 <;> simp_all <;> omega
    · by_cases hw : w < 5 + gs.length
      · have : (fun x : Fin 5 → Bool => ((⟨gs ++ [a], 0⟩ : Circuit).wires (List.ofFn x)).getD w false) = fun x => (W x).getD w false := by
          funext x
          rw [hW' x, List.getD_append _ _ _ _ (by rw [hWl]; exact hw)]
        rw [this]; exact c2 (h3 w)
      · by_cases hw2 : w = 5 + gs.length
        · have : (fun x : Fin 5 → Bool => ((⟨gs ++ [a], 0⟩ : Circuit).wires (List.ofFn x)).getD w false) = fun x => a.op.eval (a.inputs.map fun i => (W x).getD i false) := by
            funext x
            rw [hW' x, List.getD_append_right _ _ _ _ (by rw [hWl]; omega), hWl, hw2]
            simp
          rw [this]; exact c4
        · have : (fun x : Fin 5 → Bool => ((⟨gs ++ [a], 0⟩ : Circuit).wires (List.ofFn x)).getD w false) = con false := by
            funext x
            rw [hW' x, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hWl]; omega)]; rfl
          rw [this]; exact Av_con _ _ _

def okUniform (T : List (ℕ × ℕ)) (t k : ℕ) : Bool :=
  (List.finRange 5).all fun x =>
    dp t x && ([true, false].all fun c => nc (rt t x c)) &&
    (List.finRange 5).all fun y => x == y ||
      [true, false].all fun s =>
        decide (k ≤ max (vl T t x s y s) (vl T t y s x s))

theorem uniformLower {T : List (ℕ × ℕ)}
    (hT : ∀ p ∈ T, LB (fn p.1) p.2) {t k l : ℕ} {g : ℕ → Fn}
    (h : okUniform T t k = true) (hm : Min (fn t) g l)
    (hpos : 0 < l) (hu : UniformFirst g) : k ≤ l := by
  have hirr := min_irr hm hpos
  rcases hu with ha | ⟨x, y, s, he⟩
  · exact (hirr ha).elim
  have hxy : x ≠ y := by
    rintro rfl
    apply hirr
    have he' : g 0 = lit x s := by
      rw [he]
      funext v
      simp [An]
    rw [he']
    exact Av_lit _ _ _ _
  simp only [okUniform, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have hx := h x (List.mem_finRange x)
  have hy := h y (List.mem_finRange y)
  have hc := hx.2 y (List.mem_finRange y)
  rcases hc with hfalse | hc
  · exact (hxy hfalse).elim
  have hxc : ∀ c d, rs x c (fn t) ≠ con d := by
    intro c d
    rw [rs_fn]
    exact nc_con (hx.1.2 c (by cases c <;> simp)) d
  have hyc : ∀ c d, rs y c (fn t) ≠ con d := by
    intro c d
    rw [rs_fn]
    exact nc_con (hy.1.2 c (by cases c <;> simp)) d
  have h1 := vl_le hT (first hm x y s s hxy hpos he hxc)
  have h2 := vl_le hT (first hm y x s s hxy.symm hpos (by rw [he, An_comm]) hyc)
  exact (of_decide_eq_true (hc s (by cases s <;> simp))).trans (max_le h1 h2)

private def certificate : List (ℕ × ℕ × ℕ) :=
  [(4042260480, 1, 7),
   (4294963440, 1, 7),
   (3435921408, 1, 7),
   (4294954188, 1, 7),
   (3233857728, 1, 7),
   (4244438268, 1, 7),
   (4244422848, 4, 6),
   (4227907584, 5, 3),
   (4294967040, 1, 7),
   (4294963200, 2, 2),
   (4294950912, 3, 1),
   (4278190080, 1, 7),
   (4026531840, 2, 2),
   (4205445120, 3, 0),
   (4278251520, 2, 2),
   (4289392640, 4, 0),
   (3422552064, 2, 1),
   (4004118528, 3, 0),
   (4278242304, 2, 1),
   (4294953984, 2, 1),
   (4289383424, 4, 0),
   (2863267840, 1, 7),
   (4294951104, 2, 1),
   (4278108352, 5, 0),
   (4026593280, 1, 7),
   (3221274624, 2, 1),
   (4227922944, 2, 1),
   (4272619178, 3, 0),
   (4272603136, 6, 0)]

private def bounds : List (ℕ × ℕ) :=
  certificate.map fun e => (e.1, e.2.1)

private theorem bounds_sound : ∀ p ∈ bounds, LB (fn p.1) p.2 := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact chk_LB certificate [] (by simp) (by decide +kernel) e he

private theorem basicLower : LB (fn 4272603136) 6 :=
  bounds_sound (4272603136, 6) (by simp [bounds, certificate])

theorem coreLower : ∀ s, HasCircuitSize 5
    (fun x => (4272603136 : ℕ).testBit (tableIndex x)) s → 7 ≤ s := by
  rintro s ⟨C, hC, hs, hf⟩
  have hg : ∀ g ∈ C.gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hmem
    simpa using hC g hmem
  obtain ⟨g, l, hch, hl, hu, hw⟩ := chain C.gates hg
  have hmem : fn 4272603136 ∈ Av g l := by
    have h := hw C.output
    convert h using 1
    funext x
    exact (hf x).symm
  have hl6 := basicLower l ⟨g, hch, hmem⟩
  by_contra h7
  have hsz : C.gates.length ≤ s := hs
  have hlen : l = C.gates.length := by omega
  have hmin : Min (fn 4272603136) g l := ⟨hch, hmem, by
    intro j hj hcomp
    have := basicLower j hcomp
    omega⟩
  have := uniformLower bounds_sound (t := 4272603136) (k := 7)
    (by decide +kernel) hmin (by omega) (hu hlen (by omega))
  omega

end PEqualNP.Outside.V_meta_100084__k9_aux.Core

namespace PEqualNP.Outside.V_meta_100084__k9_aux.Elim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_100084__k9_aux.Elim

namespace PEqualNP.Outside.V_meta_100084__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 7 → Bool) : Bool :=
  (18444642395619328000 * 2^64 + 0 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 6]⟩], 15⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper_rows : ∀ a b c d e f g : Bool,
    witness.eval [a,b,c,d,e,f,g] = target ![a,b,c,d,e,f,g] := by decide +kernel

theorem upper : HasCircuitSize 7 target 9 := by
  refine ⟨witness, fan, by decide, ?_⟩
  intro x
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] = x := by funext i; fin_cases i <;> rfl
  have hl : List.ofFn (![x 0,x 1,x 2,x 3,x 4,x 5,x 6] : Fin 7 → Bool) =
      [x 0,x 1,x 2,x 3,x 4,x 5,x 6] := rfl
  conv_lhs => rw [← hx, hl]
  exact (upper_rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)).trans (congrArg target hx)

def perm : Fin 7 → Fin 7 := ![0,6,1,2,3,4,5]
def fSeven (x : Fin 7 → Bool) : Bool := target (x ∘ perm)
def fSix (x : Fin 6 → Bool) : Bool := fSeven (Fin.snoc x true)
def fFive (x : Fin 5 → Bool) : Bool := fSix (Fin.snoc x true)
def core (x : Fin 5 → Bool) : Bool := (4272603136 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 100000 in
theorem core_rows : ∀ a b c d e : Bool,
    fFive ![a,b,c,d,e] = core ![a,b,c,d,e] := by decide +kernel

theorem core_eq : fFive = core := by
  funext x
  have hx : ![x 0,x 1,x 2,x 3,x 4] = x := by funext i; fin_cases i <;> rfl
  exact (congrArg fFive hx.symm).trans ((core_rows (x 0) (x 1) (x 2) (x 3) (x 4)).trans (congrArg core hx))

set_option maxRecDepth 100000 in
theorem lower_from_core (hl : ∀ t, HasCircuitSize 5 core t → 7 ≤ t)
    {s : ℕ} (hs : HasCircuitSize 7 target s) : 9 ≤ s := by
  have h7 : HasCircuitSize 7 fSeven s := PEqualNP.Outside.V_meta_100084__k9_aux.Elim.relabel_size perm target s hs
  obtain ⟨r, hr, h6⟩ := PEqualNP.Outside.V_meta_100084__k9_aux.Elim.gate_elim_one 6 fSeven true s
    ⟨fun i => (49 : ℕ).testBit i.val, by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ h7
  obtain ⟨q, hq, h5⟩ := PEqualNP.Outside.V_meta_100084__k9_aux.Elim.gate_elim_one 5 fSix true r
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ h6
  change HasCircuitSize 5 fFive q at h5
  rw [core_eq] at h5
  have := hl q h5
  omega
end PEqualNP.Outside.V_meta_100084__k9

theorem PEqualNP.Outside.V_meta_100084__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18444642395619328000 * 2^64 + 0) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18444642395619328000 * 2^64 + 0) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100084__k9.upper, fun _ h => PEqualNP.Outside.V_meta_100084__k9.lower_from_core PEqualNP.Outside.V_meta_100084__k9_aux.Core.coreLower h⟩
