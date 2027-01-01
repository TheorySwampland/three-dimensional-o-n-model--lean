module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Control the scalar projection using just the signed action and conformal rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open MeasureTheory Stress
open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Meet.Restart.Tagged.Omit (transform)
open scoped ENNReal Classical

variable {μ : FieldLaw 2} {Δ : ℝ} {H : Field 2 → ℝ}

theorem signed_scalar_mem (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ)
    {p : ℝ≥0∞} (hH : MemLp H p μ.toMeasure) : MemLp (scalar H) p μ.toMeasure :=
  (memLp_finsetSum Finset.univ (f := fun g => H ∘ transform g)
    (fun g _ => hH.comp_measurePreserving (ho.transform_ae hμ g))).const_mul _

theorem signed_scalar_norm (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ)
    {p : ℝ≥0∞} (hH : MemLp H p μ.toMeasure) (hp : 1 ≤ p) :
    lpNorm (scalar H) p μ.toMeasure ≤ lpNorm H p μ.toMeasure := by
  let φ : Group3 →* Equiv.Perm Unit := 1
  let V := fun ω (_ : Unit) => H ω
  have hv : Variation V = (fun ω => |H ω|) := by
    funext ω
    simp [Variation,V]
  have he : Variation (average φ V) = (fun ω => |scalar H ω|) := by
    funext ω
    simp [Variation,V,average,pull,scalar]
  have hp' : MemLp (Variation V) p μ.toMeasure := hv.symm ▸ hH.norm
  have h := norm_bound φ (ho.transform_ae hμ) hp' hp
  rwa [he,hv,lpNorm_fun_abs (signed_scalar_mem hμ ho hH).aestronglyMeasurable,
    lpNorm_fun_abs hH.aestronglyMeasurable] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
