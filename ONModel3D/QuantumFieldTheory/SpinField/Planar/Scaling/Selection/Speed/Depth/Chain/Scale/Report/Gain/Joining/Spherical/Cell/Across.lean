module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Exterior

/-! The two-cell bound for a row is preserved when the underlying readings and their coefficients converge on the same probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference StatisticalMechanics
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {W U : Reader (A × Tag.Bits)} {ψ : RealTest}
    {p r c C a b : ℝ} {j : Fin 2} {ρ : Group3 →* Equiv.Perm A}

def Across (Q : FieldLaw 2) (p : ℝ) (H : Field 2 → ℝ) : Prop :=
  ∀ i : Site, |∫ ω, H ω * H (Meet.Restart.shift i ω) ∂Q.toMeasure| ≤
    (16:ℝ)^(2*p) * (∫ ω, H ω * H ω ∂Q.toMeasure) / (1+‖i‖)^(2*p)

theorem Across.of_high (hc : ConformalLaw Q Δ) (hq : Sphere.Positive Q Δ)
    (hx : X.localCell) (h : X.square Q) (hp : 0 ≤ p)
    (hh : Response.Block.High Q Δ p X) : Across Q p X.apply := by
  have h₀ : 0 ≤ (p + (0:ℝ)) := by rwa [add_zero]
  have hd := Response.Block.exterior hq hc hx h h₀ (by rwa [add_zero])
  intro i
  simpa only [Sphere.Row.pair,Response.Block.translated,add_zero] using hd i

variable {V : ℕ → Reader (A × Tag.Bits)} {x : ℕ → ℝ}

theorem pair_limit (h : MemLp (spin ψ j) 2 Q.toMeasure)
    (hv : Approaches Q V W) (hx : Tendsto x atTop (𝓝 c))
    (hb : ∀ n, |x n| ≤ b) {T : Field 2 → Field 2}
    (ht : MeasurePreserving T Q.toMeasure Q.toMeasure) :
    Tendsto (fun n => ∫ ω, error ψ (V n) (x n) j ω * error ψ (V n) (x n) j (T ω)
      ∂Q.toMeasure) atTop
      (𝓝 (∫ ω, error ψ W c j ω * error ψ W c j (T ω) ∂Q.toMeasure)) := by
  have hm := major_mem h b
  let D := major ψ j b
  refine tendsto_integral_of_dominated_convergence (fun ω => D ω * D (T ω))
    (fun n => ((error_measurable ..).mul
      ((error_measurable ..).comp ht.measurable)).aestronglyMeasurable)
    (hm.integrable_mul (hm.comp_measurePreserving ht)) ?_ ?_
  · intro n
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_mul]
    have he := error_le (V n) ψ j (hb n)
    exact mul_le_mul (he _) (he _) (abs_nonneg _) ((abs_nonneg _).trans (he _))
  have he := error_limit hv hx ψ j
  filter_upwards [he,ht.quasiMeasurePreserving.ae he] with ω h₁ h₂
  exact h₁.mul h₂

theorem Across.limit (hc : ConformalLaw Q Δ) (h : MemLp (spin ψ j) 2 Q.toMeasure)
    (hv : Approaches Q V W) (hx : Tendsto x atTop (𝓝 c))
    (hb : ∀ n, |x n| ≤ b) (ha : ∀ n, Across Q p (error ψ (V n) (x n) j)) :
    Across Q p (error ψ W c j) := by
  intro i
  have ht := pair_limit h hv hx hb (preserving hc i)
  have hu := pair_limit h hv hx hb (MeasurePreserving.id Q.toMeasure)
  exact le_of_tendsto_of_tendsto ht.abs
    ((hu.const_mul ((16:ℝ)^(2*p))).div_const ((1+‖i‖)^(2*p))) (.of_forall fun n => ha n i)

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
