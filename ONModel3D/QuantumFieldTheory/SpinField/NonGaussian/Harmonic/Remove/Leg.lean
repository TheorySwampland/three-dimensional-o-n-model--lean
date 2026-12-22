module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Charge

/-! Delete the chosen auxiliary dipole before estimating a transfer to its tip. The resulting inverse price uses the uniform diagonal lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

variable (h : Uniform ν x y V U B)

local notation "S" => loaded p i
local notation "b₁" => source x y i
local notation "a₁" => source y x i
local notation "Q" => pads x y p i
local notation "W" => paths V Finset.univ

include h

theorem opened (hij : i ≠ j) {A : Finset ι} (hi : i ∈ A)
    (hv : v = x j ∨ v = y j) (hy : j ∈ A → v = x j) :
    leg ν (background (source x y i) (source y x i) A) (x i) v ≤
      B * factor U B A j * W i j * corr ν (background (source x y i) (source y x i) A) := by
  let g := h.orient i
  have hc := g.bound A
  have ha : allowed b₁ a₁ A i (x i) := .inl (by simp [source])
  have hb : allowed a₁ b₁ A j v := by
    by_cases hj : j ∈ A
    · exact .inl (by simp [source,hij,hy hj])
    rcases hv with rfl|rfl
    · exact .inl (by simp [source,hij])
    · exact .inr ⟨hj,by simp [source,hij]⟩
  have he := hc.cross i j hij _ _ ha hb
  rw [show factor U B A i = B/U from ite_eq_left hi,
      mul_comm U,div_mul_cancel₀ _ g.ordinary.ne'] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (g.small.paths_mono (Finset.subset_univ _) _ _)
      (mul_nonneg g.charge.le (factor_nonneg g.ordinary g.charge ..))) hc.pos.le)

theorem return_tip (hij : i ≠ j) (hj : j ∈ S) :
    leg ν Q (x i) (y j) ≤ 2*(B/U) * W i j * corr ν Q := by
  let A := (S).erase j
  have hm : j ∉ A := Finset.notMem_erase j S
  have he : Q = background b₁ a₁ A * evaluation (y j) / evaluation (x j) := by
    have ht : S = insert j A := (Finset.insert_erase hj).symm
    unfold pads
    rw [ht,background_insert hm]
    simp only [source,ite_eq_right hij]
  have h₁ := (h.orient i).bound A
  have h₂ := h₁.half (h.orient i) hm
  rw [show b₁ j = y j from ite_eq_right hij,show a₁ j = x j from ite_eq_right hij] at h₂
  have hp : i ∈ A := Finset.mem_erase.mpr ⟨hij,mem_loaded.mpr (.inl rfl)⟩
  have hu := opened h hij hp (v := x j) (.inl rfl) (fun _ => rfl)
  rw [show factor U B A j = 1 from ite_eq_right hm,mul_one] at hu
  have hl : leg ν Q (x i) (y j) = leg ν (background b₁ a₁ A) (x i) (x j) := by
    rw [he,leg,leg]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [hl,he]
  have hU := h.base.ordinary
  have hB := h.base.charge
  have hw := h.base.small.paths_nonneg Finset.univ i j
  refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
