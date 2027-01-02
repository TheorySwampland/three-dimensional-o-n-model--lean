module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate.Paid
import Mathlib.Tactic.Ring

/-! Pass the pointwise union and its price to a product of retained pressure elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (union)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {r s B C D K : ℝ}
    {P Q R : Graph → Prop} {U V W : Graph → ℝ} {x y : Space M r}

theorem product (M : Model F) (r : ℝ) (g h : Graph) :
    atom M r g * atom M r h = atom M r (union g h) := by
  rw [atom,atom,atom,← project_product,combine_raw]

theorem Paid.product (hx : Paid M r P U B x) (hy : Paid M r Q V C y)
    (hu : ∀ g, P g → 0 ≤ U g) (hD : 0 ≤ D)
    (he : ∀ g, P g → ∀ h, Q h → R (union g h) ∧ W (union g h) ≤ D * (U g * V h)) :
    Paid M r R W (D * (B*C)) (x*y) := by
  refine ⟨mul_nonneg hD (mul_nonneg hx.nonneg hy.nonneg),?_⟩
  intro φ hφ K hK h
  rw [mul_comm x y,show K*(D*(B*C)) = (K*D*C)*B by ring]
  refine hx.test (φ.comp (LinearMap.mul ℝ _ y)) (Folded.factor (φ := φ) hφ y) _
    (mul_nonneg (mul_nonneg hK hD) hy.nonneg) ?_
  intro g hg
  change |φ (y * atom M r g)| ≤ _
  rw [mul_comm y,show K*D*C*U g = (K*D*U g)*C by ring]
  refine hy.test (φ.comp (LinearMap.mul ℝ _ (atom M r g)))
    (Folded.factor (φ := φ) hφ _) _ (mul_nonneg (mul_nonneg hK hD) (hu _ hg)) ?_
  intro t ht
  change |φ (atom M r g * atom M r t)| ≤ _
  rw [Estimate.product]
  obtain ⟨hr,hw⟩ := he g hg t ht
  exact (h _ hr).trans ((mul_le_mul_of_nonneg_left hw hK).trans_eq (by ring))

theorem Paid.scalar (hx : Paid M r P U B x) (a : ℝ) :
    Paid M r P U (|a| * B) (a • x) := by
  refine ⟨mul_nonneg (abs_nonneg _) hx.nonneg,?_⟩
  intro φ hφ K hK h
  rw [map_smul,smul_eq_mul,abs_mul,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hx.test φ hφ _ hK h) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate
end
