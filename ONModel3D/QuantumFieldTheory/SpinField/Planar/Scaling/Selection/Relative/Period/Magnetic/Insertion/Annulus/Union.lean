module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cancel
import Mathlib.Tactic.Linarith

/-! Strip the insertion radius under every scalar measurement and adjoin the distant integral to the bounded region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical


variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f g : ℕ → Vector → J} {x y : J} {s t : Set Vector}

open Network.Flow (Family)
open Network.Flow.Joint.Density (Integral lifted)

theorem union {f : Vector → J} (h : Total s f x) (k : Total t f y)
    (ht : MeasurableSet t) (hd : Disjoint s t) : Total (s ∪ t) f (x+y) := by
  intro μ
  exact ⟨(h μ).1.union (k μ).1,by
    rw [map_add,(h μ).2,(k μ).2,setIntegral_union hd ht (h μ).1 (k μ).1]⟩

theorem unscale {κ : Type} {F : Network.Flow.Frame κ} {N : Network.Flow.Tuning κ}
    {I : Family → Vector → J} {w : Family}
    (h : Integral F N w (lifted I) s x) :
    Total s (I w) x := by
  intro μ
  let g := F.around N.fine w
  have he (y : Vector) : ((g y).2.val^3)⁻¹ * μ (lifted I w (g y)) = μ (I w y) := by
    rw [lifted,map_smul,smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero _ (g y).2.property.ne')]
    rfl
  have hh := h μ
  change IntegrableOn (fun y => ((g y).2.val^3)⁻¹ * μ (lifted I w (g y))) s ∧
    μ x = ∫ y in s, ((g y).2.val^3)⁻¹ * μ (lifted I w (g y)) at hh
  simpa only [he] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end
