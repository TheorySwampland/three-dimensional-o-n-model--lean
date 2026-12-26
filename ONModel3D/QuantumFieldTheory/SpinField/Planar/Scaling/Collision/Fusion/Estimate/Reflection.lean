module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Reading
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis

/-! Reflect the complex square of the entire weighted window against one
double charge. Positivity of the charged moments controls the smaller cube
without expanding the reflected norm of the window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian
open Dipole (realPair mirrorPair)
open Dipole.Reflection (single)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped ComplexConjugate

variable {ν : State} {r R : ℕ} {w : Site → ℝ}

private theorem smear_continuous (r : ℕ) (w : Site → ℝ) : Continuous (smear r w) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (Dipole.Reflection.continuous_single x)

private theorem smear_local (r : ℕ) (w : Site → ℝ) (σ τ : SpinConfiguration 2)
    (h : Set.EqOn σ τ (box (3*r) : Set Site)) : (smear r w ^ 2) σ = (smear r w ^ 2) τ := by
  rw [Pi.pow_apply, Pi.pow_apply]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun u hu => by rw [h hu])

private theorem smear_pair (ν : State) (r : ℕ) (w : Site → ℝ) (x : Site) :
    realPair ν (smear r w ^ 2) (single x ^ 2) =
      ∑ u ∈ box (3*r), ∑ v ∈ box (3*r), w u * w v * H ν x u v := by
  let T (u v : Site) (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ x) * XY.point (σ x) / (XY.point (σ u) * XY.point (σ v)))
  have hi (u v) : Integrable (fun σ => w u * w v * T u v σ) ν.toMeasure := by
    have ht : Continuous (T u v) := by unfold T; apply XY.continuous_re.comp; fun_prop
    exact (ht.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have he (σ) : (single x σ ^ 2 * conj (smear r w σ ^ 2)).re =
      ∑ u ∈ box (3*r), ∑ v ∈ box (3*r), w u * w v * T u v σ := by
    rw [sq (smear r w σ), smear, Finset.sum_mul_sum]
    simp only [map_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold T XY.re
    rw [← Complex.re_ofReal_mul]
    simp only [single, sq, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul,
      Complex.conj_ofReal, Complex.ofReal_mul]
    exact congrArg Complex.re (by ac_rfl)
  rw [Dipole.realPair_comm, realPair]
  simp only [Pi.pow_apply, he]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _

private theorem window_bound (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hw : Window r w) (x : Site) :
    (∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), H ν x u v) ≤
      (r : ℝ)^6 * realPair ν (smear r w ^ 2) (single x ^ 2) := by
  have hu (u : Site) (h : u ∈ box (5*r/2)) : w u = (r : ℝ)⁻¹ ^ 3 :=
    le_antisymm (hw.upper u) (hw.lower u h)
  have hs : box (5*r/2) ⊆ box (3*r) := Critical.Cut.box_subset (by omega)
  have hn (u v : Site) : 0 ≤ w u * w v * H ν x u v :=
    mul_nonneg (mul_nonneg (hw.nonneg _) (hw.nonneg _)) (H_nonneg hν _ _ _)
  rw [smear_pair]
  calc
    _ = (r : ℝ)^6 * ∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), w u * w v * H ν x u v := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u h => Finset.sum_congr rfl fun v h' => ?_
      rw [hu u h, hu v h']
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hn u v)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun u _ _ =>
        Finset.sum_nonneg fun v _ => hn u v

private theorem window_norm (ν : State) (r R : ℕ) (w : Site → ℝ) :
    mirrorPair ν 0 (4 * (R : ℤ)) (smear r w ^ 2) = M ν r R w := by
  let T := axisReflection 0 (4 * (R : ℤ))
  have ht : Continuous (fun σ : SpinConfiguration 2 => σ ∘ T) :=
    continuous_pi fun i => continuous_apply (T i)
  have hc := (smear_continuous r w).pow 2
  have hp := hc.mul (Complex.continuous_conj.comp (hc.comp ht))
  rw [mirrorPair, Normal.axis_mirror, realPair]
  exact integral_re (hp.integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem far_norm (ν : State) (R : ℕ) :
    mirrorPair ν 0 (4 * (R : ℤ)) (single (far R) ^ 2) = Charge.axial ν (4*R) := by
  have he : axisReflection 0 (4 * (R : ℤ)) (far R) = 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [axisReflection, far, hi]
  rw [mirrorPair, Normal.axis_mirror, realPair, Charge.axial, Charge.kernel]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Pi.pow_apply, single, Function.comp_apply, he]
  simp only [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow,
    far, Nat.cast_mul, Nat.cast_ofNat, mul_pow, map_pow]

/-- The mirror through coordinate 2R sends the far mark to the origin.
The square of its reflected norm is bounded by the axial harmonic at R. -/
theorem reflection (hν : IsFreeBoundaryState betaChi ν) : Reflection ν := by
  intro r R hr hR w hw
  have hA : (box (3*r) : Set Site) ⊆ {x | 2 * x 0 ≤ 4 * (R : ℤ)} := by
    intro x hx
    have hu := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
    change 2 * x 0 ≤ 4 * (R : ℤ)
    omega
  have hB : {far R} ⊆ {x : Site | 4 * (R : ℤ) ≤ 2 * x 0} := by
    rw [Set.singleton_subset_iff]
    simp only [Set.mem_ofPred_eq, far, Pi.single_eq_same]
    omega
  have hc : Continuous (smear r w ^ 2) := (smear_continuous r w).pow 2
  have hh := Dipole.reflection_sq_le hν 0 (le_refl (4 * (R : ℤ))) (Finset.finite_toSet _) hA
    (Set.finite_singleton _) hB hc (smear_local r w)
    (show Continuous (single (far R) ^ 2) from (Dipole.Reflection.continuous_single _).pow 2)
    (fun σ τ h => congrArg (· ^ 2) (Dipole.Reflection.single_local _ σ τ h))
  have hn := Dipole.mirrorPair_nonneg_left hν 0 (Finset.finite_toSet _) hA hc (smear_local r w)
  rw [far_norm] at hh
  have hk : Charge.axial ν (4 * R) ≤ B ν R ^ 2 := by
    rw [B, Qualification.amplitude, Real.sq_sqrt (Charge.axial_nonneg hν _)]
    exact Charge.axial_antitone hν (by omega)
  have hm := hh.trans (mul_le_mul_of_nonneg_left hk hn)
  rw [window_norm] at hm
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => H_nonneg hν _ u v) (window_bound hν hr hw (far R)) 2).trans ?_
  rw [mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
