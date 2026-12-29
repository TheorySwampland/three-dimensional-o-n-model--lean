module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report

/-! Group projection of the field term commutes with the
full-cell sum and is contractive in every integral norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open MeasureTheory Stress
open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Meet.Restart.Tagged.Omit (transform)
open scoped ENNReal Classical

variable {μ : FieldLaw 2} {Δ : ℝ} {H : Field 2 → ℝ}

def scalar (H : Field 2 → ℝ) (ω : Field 2) :=
  (Fintype.card Group3:ℝ)⁻¹ * ∑ g, H (transform g ω)

theorem scalar_invariant (H : Field 2 → ℝ) (g : Group3) (ω : Field 2) :
    scalar H (transform g ω) = scalar H ω := by
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_)
  rw [transform_product]
  rfl

theorem scalar_block (Δ : ℝ) (m : ℕ) (H : Field 2 → ℝ) :
    scalar (blockField Δ m H) = blockField Δ m (scalar H) := by
  funext ω
  simp only [scalar,blockField]
  conv_rhs => rw [← Finset.mul_sum,Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => ?_)
  refine Fintype.sum_equiv (digit g.1 m) _ _ fun i => ?_
  rw [child_transform]
  rfl

theorem scalar_fixed (hH : ∀ᵐ ω ∂μ.toMeasure, ∀ g, H (transform g ω) = H ω) :
    scalar H =ᵐ[μ.toMeasure] H := by
  filter_upwards [hH] with ω hω
  simp only [scalar,hω,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0)]

theorem scalar_mem (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ)
    {p : ℝ≥0∞} (hH : MemLp H p μ.toMeasure) : MemLp (scalar H) p μ.toMeasure :=
  (memLp_finsetSum Finset.univ (f := fun g => H ∘ transform g)
    (fun g _ => hH.comp_measurePreserving (transform_ae hμ ho g))).const_mul _

theorem scalar_norm (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ)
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
  have h := norm_bound φ (transform_ae hμ ho) hp' hp
  rwa [he,hv,lpNorm_fun_abs (scalar_mem hμ ho hH).aestronglyMeasurable,
    lpNorm_fun_abs hH.aestronglyMeasurable] at h

theorem scalar_moment (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ)
    {p : ℕ} (hH : MemLp H p μ.toMeasure) :
    (∫ ω, |scalar H ω| ^ p ∂μ.toMeasure) ≤ ∫ ω, |H ω| ^ p ∂μ.toMeasure := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp only [pow_zero,le_refl]
  have hs := (scalar_mem hμ ho hH).aestronglyMeasurable
  have ht := hH.aestronglyMeasurable
  rw [Color.moment_eq hp (fun ω => abs_nonneg (scalar H ω)) hs.norm,
    Color.moment_eq hp (fun ω => abs_nonneg (H ω)) ht.norm,
    lpNorm_fun_abs hs,lpNorm_fun_abs ht]
  exact pow_le_pow_left₀ lpNorm_nonneg (scalar_norm hμ ho hH (by exact_mod_cast hp)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
