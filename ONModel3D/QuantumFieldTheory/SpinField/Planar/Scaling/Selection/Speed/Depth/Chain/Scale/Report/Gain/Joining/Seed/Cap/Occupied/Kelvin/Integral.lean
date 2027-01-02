module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Point

/-! Transport an arbitrary finite magnetic kernel through the reflection of the physical cap with its full change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Finset Critical
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)
open Letter.Period.Magnetic.Initial.Window (change_scale image)
open scoped Classical

variable {f : RealTest} {n : ℕ} {Δ : ℝ} (c : Point 2) (r : Spacing)

open FirstZero.Ball (integrate)

theorem integral_inward (K : Config 2 n → ℝ) (f : Fin n → RealTest) :
    integrate K f = r.val^(3*n) *
      integrate (fun x => K (Letter.Period.Magnetic.Initial.Window.image r c x)) (inward c r ∘ f) := by
  unfold integrate
  rw [change_scale _ r c]
  refine congrArg (r.val^(3*n) * ·) (integral_congr_ae (.of_forall fun x => ?_))
  exact congrArg (_ * ·) (prod_congr rfl fun i _ => (inward_apply c r (f i) (x i)).symm)

theorem integral_conjugate (Δ : ℝ) (K : Config 2 n → ℝ) (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) (ho : ∀ i, c ∉ tsupport ⇑(f i)) :
    integrate K (conjugate c r Δ ∘ f) =
      integrate (fun x => (∏ i, (Reverse.dilation c r.val (x i))^Δ) *
        K (Reverse.reflected c r.val ∘ x)) f := by
  have he : inward c r ∘ (conjugate c r Δ ∘ f) = kelvin Δ ∘ (inward c r ∘ f) := by
    funext i
    refine SchwartzMap.ext fun y => ?_
    exact (inward_apply ..).trans (outward_image ..)
  rw [integral_inward c r K,integral_inward c r _ f,he,
    (kelvin_acts Δ).integrate_pull _ (inward c r ∘ f) (fun i => inward_good c r (hc i) (ho i))]
  refine congrArg (r.val^(3*n) * ·) ?_
  refine congrArg (fun G : Config 2 n → ℝ => integrate G (inward c r ∘ f)) ?_
  funext x
  change (∏ i, QFTInfra.Foundation.radius (x i)^(2 * -Δ)) *
      K (fun i => r.val • UniqueCFT.Kelvin.inv (x i) + c) =
    (∏ i, (Reverse.dilation c r.val (r.val • x i + c))^Δ) *
      K (fun i => Reverse.reflected c r.val (r.val • x i + c))
  simp only [point,primary]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
