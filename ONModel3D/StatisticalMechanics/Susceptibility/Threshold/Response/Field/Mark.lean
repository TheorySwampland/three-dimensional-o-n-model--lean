module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window.Move
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold

/-! Complex coefficients on a lattice character. The real part of the
coefficient is the only part that contributes to a cosine covariance.
A common rotation kills the unbalanced characters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field

open Filter MeasureTheory PhaseDiagram Synchronous QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Arm
open NonGaussian.Dipole (local_charge)

variable {β : ℝ} {p : XY.Charge Site}

def mark (β : ℝ) (p : XY.Charge Site) : Reading →ₗ[ℝ] ℝ where
  toFun X := cov (XY.freeState β) X (cosine p)
  map_add' X Y := by
    simp only [cov, add_mul, map_add]
    exact add_sub_add_comm ..
  map_smul' c X := by simp only [cov, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc, mul_sub, RingHom.id_apply]

theorem mark_apply (β : ℝ) (p : XY.Charge Site) (X : Reading) :
    mark β p X = cov (XY.freeState β) X (cosine p) := rfl

def atom (q : XY.Charge Site) (z : ℂ) : Reading :=
  ⟨fun σ => (z * (q (XY.points Site σ) : ℂ)).re,
    Complex.continuous_re.comp (continuous_const.mul (continuous_subtypeVal.comp
      ((map_continuous q).comp (XY.points Site).continuous)))⟩

theorem atom_apply (q : XY.Charge Site) (z : ℂ) (σ : SpinConfiguration 2) :
    atom q z σ = (z * (q (XY.points Site σ) : ℂ)).re := rfl

private theorem mean_atom (hβ : 0 ≤ β) (q : XY.Charge Site) (z : ℂ) :
    E (XY.freeState β) (atom q z) = z.re * E (XY.freeState β) (cosine q) := by
  obtain ⟨Λ, hΛ, h⟩ := ((local_charge q).and (eventually_ge_atTop ({0} : Finset Site))).exists
  let r := relabel (retract (h (Finset.mem_singleton_self 0))) q
  have hr : relabel Subtype.val r = q := by
    apply DFunLike.ext
    intro u
    exact hΛ _ u (fun i hi => congrArg u (retract_val _ hi))
  have hc : Continuous (fun σ : SpinConfiguration 2 => z * (q (XY.points Site σ) : ℂ)) :=
    continuous_const.mul (continuous_subtypeVal.comp
      ((map_continuous q).comp (XY.points Site).continuous))
  rw [E_apply]
  change (∫ σ, (z * (q (XY.points Site σ) : ℂ)).re ∂(XY.freeState β).toMeasure) =
    z.re * readCharge (XY.freeState β) q
  refine (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    (μ := (XY.freeState β).toMeasure))).trans ?_
  change (∫ σ, z * (q (XY.points Site σ) : ℂ) ∂(XY.freeState β).toMeasure).re = _
  rw [integral_const_mul,
    ← hr, readCharge_moment]
  change (z * XY.moment (XY.freeState β) r).re = _
  rw [Complex.mul_re, XY.free_moment_real hβ, mul_zero, sub_zero]

private theorem product (p q : XY.Charge Site) (z : ℂ) :
    atom q z * cosine p = (1/2:ℝ) • (atom (q*p) z + atom (q/p) z) := by
  ext σ
  let u := XY.points Site σ
  change (z * (q u : ℂ)).re * (p u : ℂ).re =
    (1/2:ℝ) * ((z * ((q u * p u : Circle) : ℂ)).re + (z * ((q u / p u : Circle) : ℂ)).re)
  rw [div_eq_mul_inv (q u), Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem mark_atom (hβ : 0 ≤ β) (p q : XY.Charge Site) (z : ℂ) :
    mark β p (atom q z) = z.re * cov (XY.freeState β) (cosine q) (cosine p) := by
  rw [mark_apply, cov, product, map_smul, map_add, smul_eq_mul,
    mean_atom hβ, mean_atom hβ, mean_atom hβ, cov_cosine]
  ring

private theorem flip (hβ : 0 ≤ β) (q : XY.Charge Site) {a : Circle}
    (ha : (q (fun _ => a) : ℂ) = -1) :
    E (XY.freeState β) (cosine q) = 0 := by
  have he (σ : SpinConfiguration 2) :
      cosine q (Critical.rotate (XY.spinMul a) σ) = -cosine q σ := by
    have h : XY.points Site (Critical.rotate (XY.spinMul a) σ) =
        (fun _ => a) * XY.points Site σ := funext fun i => XY.point_rotate a (σ i)
    rw [cosine_apply, cosine_apply, h, map_mul, XY.re, Circle.coe_mul, ha, neg_one_mul,
      Complex.neg_re]
    rfl
  have hi := (Critical.spinSymmetric_of_isotropic (XY.freeState_isotropic hβ)).integral_rotate
    (XY.spinMul a) (cosine q).continuous
  simp only [he, integral_neg] at hi
  rw [E_apply]
  linarith only [hi]

theorem mark_zero (hβ : 0 ≤ β) (hp : ∀ b : Circle, p (fun _ => b) = 1)
    (q : XY.Charge Site) (z : ℂ) {a : Circle} (ha : (q (fun _ => a) : ℂ) = -1) :
    mark β p (atom q z) = 0 := by
  have h₁ : ((q*p) (fun _ => a) : ℂ) = -1 := by
    change ((q (fun _ => a) * p (fun _ => a) : Circle) : ℂ) = -1
    rw [hp, mul_one, ha]
  have h₂ : ((q/p) (fun _ => a) : ℂ) = -1 := by
    change ((q (fun _ => a) / p (fun _ => a) : Circle) : ℂ) = -1
    rw [hp, div_one, ha]
  rw [mark_atom hβ, cov_cosine, flip hβ _ h₁, flip hβ _ h₂, flip hβ _ ha]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field
end
