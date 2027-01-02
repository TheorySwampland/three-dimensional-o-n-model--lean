module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-! Keep the center and reflection distance on the same mesh. The formula holds for signed bounded cylinders and the original, unmodified law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Planar.Recovery (location)
open Stress.Fixed
open scoped Classical Topology

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {b r R : Spacing} {x c : Point 2} {X : Field 2 → ℝ} {m : ℕ}

open Letter.Packet.Field
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Recovery.Letter.Restart.Symmetry (point_linear)
open Meet.Restart.Tagged.Omit (rotate spatial)

variable {U : Set (Point 2)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2}

theorem island_mean (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ)) (x : Point 2)
    (hX : Exterior.Cylinder U X) :
    Tendsto (fun k => ∫ σ, island S z (a k) x X σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, X (Annulus.move (-x) ω) ∂μ.toMeasure)) := by
  obtain ⟨C,hC,hb⟩ := hX.bounded
  have ht := moving_bounded hS hl (round_center ha x).neg
    (F := fun ω v => X (Annulus.move v ω)) (cylinder_move hX) hC.le
    (fun ω v => (Real.norm_eq_abs _).symm.trans_le (hb _))
  exact ht.congr fun k => integral_congr_ae (.of_forall fun σ => (island_eq hS z _ _ _ σ).symm)

theorem island_mirror (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ)) (x : Point 2) (r : Spacing)
    (hX : Exterior.Cylinder U X) :
    Tendsto (fun k => Shell.mirror ν (island S z (a k) x X) (2*extent (a k) r)) atTop
      (𝓝 (Real.sqrt (∫ ω, X (Annulus.move (-x) ω) *
        X (Annulus.move (-x) (reflect r.val ω)) ∂μ.toMeasure))) := by
  let F (ω : Field 2) (q : Point 2 × ℝ) :=
    X (Annulus.move q.1 ω) * X (Annulus.move q.1 (reflect q.2 ω))
  have hc : Continuous (Function.uncurry F) :=
    ((cylinder_move hX).comp (continuous_fst.prodMk continuous_snd.fst)).mul (moving_reflect hX)
  obtain ⟨C,hC,hb⟩ := hX.bounded
  have hu (ω : Field 2) (q : Point 2 × ℝ) : |F ω q| ≤ C*C := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hb _))
      ((Real.norm_eq_abs _).symm.trans_le (hb _)) (abs_nonneg _) hC.le
  have ht := moving_bounded hS hl ((round_center ha x).neg.prodMk_nhds (round_radius ha r))
    hc (mul_nonneg hC.le hC.le) hu
  refine ht.sqrt.congr fun k => congrArg Real.sqrt ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change F (sample S z (a k) σ) _ = island S z (a k) x X σ *
    island S z (a k) x X (σ ∘ axisReflection 2 (2 * (2 * extent (a k) r : ℕ)))
  rw [island_eq hS,island_eq hS,sample_reflect hS]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
