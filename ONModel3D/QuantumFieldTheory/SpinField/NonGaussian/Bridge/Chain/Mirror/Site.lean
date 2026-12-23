module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Spin

/-! Double and magnetic windows on lattice sites, and their reflection in a lattice mirror. In the free state the two centred double windows on opposite sides have a nonnegative expectation against the exponential of every symmetric magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
variable {D : Finset Site} {v V : Site → ℝ} {σ τ : SpinConfiguration 2} {c s : ℝ}

def siteDial (D : Finset Site) (V : Site → ℝ) (σ : SpinConfiguration 2) :=
  ∑ x ∈ D, V x * (((XY.point (σ x) : Circle) : ℂ)^2).re

def siteField (D : Finset Site) (v : Site → ℝ) (σ : SpinConfiguration 2) :=
  2 * ∑ x ∈ D, v x * (σ x).val 0

theorem continuous_siteDial (D : Finset Site) (V : Site → ℝ) : Continuous (siteDial D V) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (Complex.continuous_re.comp
    ((continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply x))).pow 2))

theorem continuous_siteField (D : Finset Site) (v : Site → ℝ) : Continuous (siteField D v) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul
    (by fun_prop))

theorem siteDial_congr (h : ∀ x ∈ D, V x ≠ 0 → σ x = τ x) : siteDial D V σ = siteDial D V τ :=
  Finset.sum_congr rfl fun x hx => by
    by_cases hv : V x = 0
    · rw [hv,zero_mul,zero_mul]
    · rw [h x hx hv]

theorem siteField_congr (h : ∀ x ∈ D, v x ≠ 0 → σ x = τ x) : siteField D v σ = siteField D v τ :=
  congrArg (2 * ·) (Finset.sum_congr rfl fun x hx => by
    by_cases hv : v x = 0
    · rw [hv,zero_mul,zero_mul]
    · rw [h x hx hv])

variable {n : Normal} {k : ℤ}

theorem mirror_sum (hD : ∀ x ∈ D, n.mirror k x ∈ D) (F : Site → ℝ) :
    (∑ x ∈ D, F (n.mirror k x)) = ∑ x ∈ D, F x :=
  Finset.sum_bij' (fun x _ => n.mirror k x) (fun x _ => n.mirror k x) hD hD
    (fun x _ => n.mirror_involutive k x) (fun x _ => n.mirror_involutive k x) fun _ _ => rfl

theorem siteDial_mirror (hD : ∀ x ∈ D, n.mirror k x ∈ D) (V : Site → ℝ) (σ : SpinConfiguration 2) :
    siteDial D V (σ ∘ n.mirror k) = siteDial D (V ∘ n.mirror k) σ := by
  rw [siteDial,siteDial,← mirror_sum hD]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Function.comp_apply,Function.comp_apply,n.mirror_involutive k x]

theorem siteField_mirror (hD : ∀ x ∈ D, n.mirror k x ∈ D) (v : Site → ℝ) (σ : SpinConfiguration 2) :
    siteField D v (σ ∘ n.mirror k) = siteField D (v ∘ n.mirror k) σ := by
  rw [siteField,siteField,← mirror_sum hD]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by
    rw [Function.comp_apply,Function.comp_apply,n.mirror_involutive k x]

/-- The part of a symmetric window on the upper side, with half of its values on the mirror. -/
def upper (n : Normal) (k : ℤ) (v : Site → ℝ) (x : Site) :=
  if k < n.ht x then v x else if n.ht x = k then v x / 2 else 0

theorem upper_add (hv : ∀ x, v (n.mirror k x) = v x) (x : Site) :
    upper n k v x + upper n k v (n.mirror k x) = v x := by
  unfold upper
  rw [n.ht_mirror,hv]
  rcases lt_trichotomy (n.ht x) k with h | h | h
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),zero_add]
  · rw [ite_eq_right (by omega),ite_eq_left h,ite_eq_right (by omega),ite_eq_left (by omega),
      add_halves]
  · rw [ite_eq_left h,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

def siteWave (D : Finset Site) (V V' v : Site → ℝ) (s c : ℝ) (σ : SpinConfiguration 2) :=
  (siteDial D V σ - c) * (siteDial D V' σ - c) * Real.exp (s * siteField D v σ)

theorem site_positive {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hD : ∀ x ∈ D, n.mirror k x ∈ D)
    (hV : ∀ x, V x ≠ 0 → k ≤ n.ht x) (hv : ∀ x, v (n.mirror k x) = v x) (s c : ℝ) :
    0 ≤ ∫ σ, siteWave D V (V ∘ n.mirror k) v s c σ ∂ν.toMeasure := by
  let F (σ : SpinConfiguration 2) := (siteDial D V σ - c) *
    Real.exp (s * siteField D (upper n k v) σ)
  have hc : Continuous F := ((continuous_siteDial _ _).sub continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_siteField _ _)))
  have hF : IsLocalL2 ν.toMeasure {x | x ∈ D ∧ k ≤ n.ht x} F := by
    refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ h => ?_⟩
    dsimp only [F]
    rw [siteDial_congr fun x hx hn => h x ⟨hx,hV x hn⟩,siteField_congr fun x hx hn => h x ⟨hx,?_⟩]
    unfold upper at hn
    by_contra! hl
    exact hn (by rw [ite_eq_right (by omega),ite_eq_right (by omega)])
  have hp := Dipole.Reflection.scalar_nonneg (k := k)
    (A := {x | x ∈ D ∧ k ≤ n.ht x}) (Threshold.reflected hν).1 n
    (D.finite_toSet.subset fun x hx => hx.1) (.inr fun x hx => hx.2) hF
  refine hp.trans_eq (integral_congr_ae (.of_forall fun σ => ?_))
  have he : siteField D (upper n k v) σ + siteField D (upper n k v ∘ n.mirror k) σ =
      siteField D v σ := by
    rw [siteField,siteField,siteField,← mul_add,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by
      rw [← add_mul,Function.comp_apply,upper_add hv]
  dsimp only [F,siteWave]
  rw [siteDial_mirror hD,siteField_mirror hD,← he,mul_add,Real.exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
