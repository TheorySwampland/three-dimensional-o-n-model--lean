module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance

/-! Add auxiliary dipoles one at a time, allowing the last dipole
to have the opposite orientation. A single long line in the reversed
term suffices because the scale ratio may depend on the label count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

def pad (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (Y : List Site) : ℝ :=
  reading ν s 1 (Y.map Slot.window) (Y.map Slot.fixed)

def auxiliary (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (x : Site)
    (Y : List Site) : ℝ :=
  reading ν s 1 (.fixed x :: Y.map Slot.window) (.window x :: Y.map Slot.fixed)

private theorem small_error (n : ℕ) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, j ≤ n → ∀ a : ℝ, 0 ≤ a →
      j * (j.factorial * (C * a)^j * (d*a)) ≤ ε * a^(j+1) := by
  let B := ((n:ℝ)+1) * n.factorial * C^n
  have hp : 0 < C := zero_lt_one.trans_le hc
  have hb : 0 < B := by have := Nat.factorial_pos n; unfold B; positivity
  refine ⟨ε/B,by positivity,fun j hj a ha => ?_⟩
  have h : (j:ℝ) * j.factorial * C^j ≤ B :=
    mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_le.mpr (Nat.factorial_le hj)) (by positivity) (by positivity))
      (pow_le_pow_right₀ hc hj) (by positivity) (by positivity)
  calc
    _ = ((j:ℝ) * j.factorial * C^j) * (ε/B * a^(j+1)) := by rw [mul_pow, pow_succ]; ring
    _ ≤ B * (ε/B * a^(j+1)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

theorem add_dipole (hν : IsFreeBoundaryState β ν) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ s : ℕ, 0 < s → ∀ (x : Site) (Y : List Site), Y.length ≤ n →
      (∀ y ∈ Y, Far (L*s) x y) →
        pad ν s Y * magnetic ν s ≤ pad ν s (x::Y) + ε * magnetic ν s ^ (Y.length+1) ∧
        pad ν s Y * magnetic ν s ≤ auxiliary ν s x Y + ε * magnetic ν s ^ (Y.length+1) := by
  obtain ⟨C,hc,hp⟩ := pair_bound hν
  obtain ⟨d,hd,hu⟩ := small_error n hc he
  obtain ⟨L,hL,h⟩ := far_pair hν hd
  refine ⟨L,hL,fun s hs x Y hy hf => ?_⟩
  have ha := magnetic_pos hν s
  have hC := zero_lt_one.trans_le hc
  have ht (a b : Slot) (hdg : reading ν s 1 [a] [b] = magnetic ν s)
      (hb : ∀ y ∈ Y, reading ν s 1 [b] [.fixed y] ≤ d * magnetic ν s) :
      pad ν s Y * magnetic ν s ≤
        reading ν s 1 (a::Y.map Slot.window) (b::Y.map Slot.fixed) +
        ε * magnetic ν s ^ (Y.length+1) := by
    have hk := lower_step hν (s := s) (T := C * magnetic ν s) (d := d * magnetic ν s)
      (by positivity) a b (Y.map Slot.window) (Y.map Slot.fixed) (by simp)
      (by
        intro u hu v _
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
        exact hp s hs _ _ (by cases v <;> trivial))
      (by
        intro c hc
        obtain ⟨y,hY,rfl⟩ := List.mem_map.mp hc
        exact hb y hY)
    rw [hdg, List.length_map] at hk
    exact hk.trans (add_le_add le_rfl (hu _ hy _ ha.le))
  refine ⟨ht (.window x) (.fixed x) (reading_diagonal hν s x)
    (fun y hY => (h s hs x y (hf y hY)).1), ht (.fixed x) (.window x) ?_
      (fun y hY => (h s hs x y (hf y hY)).2)⟩
  rw [reading_flip,inv_one,reading_diagonal hν]

private theorem induct_count {s n : ℕ} {ε : ℝ}
    (hν : IsFreeBoundaryState β ν)
    {R : ℕ}
    (h : ∀ (x : Site) (Y : List Site), Y.length ≤ n → (∀ y ∈ Y, Far R x y) →
      pad ν s Y * magnetic ν s ≤ pad ν s (x::Y) + ε * magnetic ν s ^ (Y.length+1))
    (Y : List Site) (hy : Y.length ≤ n) (hs : Y.Pairwise (Far R)) :
    magnetic ν s ^ Y.length ≤ pad ν s Y + ε * Y.length * magnetic ν s ^ Y.length := by
  induction Y with
  | nil => simp [pad]
  | cons y Y ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hs
    have hl : Y.length ≤ n := by simp only [List.length_cons] at hy; omega
    have hk := mul_le_mul_of_nonneg_right (ih hl ht) (magnetic_pos hν s).le
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    have hu := h y Y hl hf
    rw [pow_succ] at hu
    linarith only [hk,hu]

theorem auxiliary_lower (hν : IsFreeBoundaryState β ν) (n : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ s : ℕ, 0 < s → ∀ (x : Site) (Y : List Site), Y.length ≤ n →
      (x::Y).Pairwise (Far (L*s)) →
        magnetic ν s ^ (Y.length+1) / 2 ≤ auxiliary ν s x Y := by
  let ε := 1 / (2*((n:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨L,hL,h⟩ := add_dipole hν n he
  refine ⟨L,hL,fun s hs x Y hy hf => ?_⟩
  obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hf
  have hu := (h s hs x Y hy hx).2
  have hp := (magnetic_pos hν s).le
  have hk := mul_le_mul_of_nonneg_right
    (induct_count hν (R := L*s) (fun a Q hq hr => (h s hs a Q hq hr).1) Y hy ht) hp
  have hc : ε*((Y.length:ℝ)+1) ≤ 1/2 := by
    unfold ε
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [(Nat.cast_le.mpr hy : (Y.length:ℝ) ≤ n)]
  have hb := mul_le_mul_of_nonneg_right hc (pow_nonneg hp (Y.length+1))
  rw [pow_succ] at hu hb ⊢
  linarith only [hk,hu,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
