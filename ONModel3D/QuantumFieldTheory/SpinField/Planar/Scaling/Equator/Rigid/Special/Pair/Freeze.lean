module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Mirror

/-! One mirror for the transfer to an unsmoothed fixed physical mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

theorem freeze (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ j, (n:ℝ)^4 * Shell.mirror ν
        (divergence (reading U (reportScale α κ) A n) j) ⌊ρ*n⌋₊ ≤ B * ε^δ +
        (n:ℝ)^4 * Shell.mirror ν (divergence (U ((n:ℝ)*ε) (depth A ε)) j) ⌊ρ/2*n⌋₊ := by
  obtain ⟨δ,B,hδ,hB,hc⟩ := Width.mirror hν hk hA hp hU hr hρ hu
  refine ⟨δ,B,hδ,hB,?_⟩
  filter_upwards [hc,Width.support (W := W) (Y := Y) hν hk hA hp hρ,
    Width.support_fixed (W := W) (Y := Y) hν hk hA hρ,
    Smooth.divergence hν W Y hk hA hρ] with ε he hx hy hz
  filter_upwards [he,hx,hy,hz] with n hn h₁ h₂ h₃
  intro U j
  have hs := Displacement.add_le hν (h₁ j) (h₂ j)
  rw [divergence_sub,sub_add_cancel,← divergence_sub] at hs
  have hi := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)^4)
  rw [mul_add] at hi
  exact hi.trans (add_le_add (hn j) (mul_le_mul_of_nonneg_left (h₃ j) (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
