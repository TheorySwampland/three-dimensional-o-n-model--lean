module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Reading
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! Reflect across the plane at twice the outer radius. Two
independent far endpoints have a reflected norm controlled by
ordinary axial readings, even when the two labels coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian
open Bridge (fourPoint)
open Return (Active)
open Collision (State)
open Collision.Fusion (A M Window smear)
open Collision.Fusion.Estimate (window_norm smear_continuous smear_local)
open Dipole (realPair mirrorPair)
open Dipole.Reflection (single)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped ComplexConjugate

variable {ν : State} {r R : ℕ} {w : Site → ℝ} {x z : Site}

theorem nonneg (hν : Active ν) (x z u v : Site) : 0 ≤ fourPoint ν x z u v := by
  obtain ⟨β,hβ,rfl⟩ := hν
  exact Bridge.fourPoint_nonneg hβ.1.le x z u v

private theorem smear_pair (ν : State) (r : ℕ) (w : Site → ℝ) (x z : Site) :
    realPair ν (smear r w ^ 2) (single x * single z) =
      ∑ u ∈ box (3*r), ∑ v ∈ box (3*r), w u * w v * fourPoint ν x z u v := by
  let T (u v : Site) (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ x) * XY.point (σ z) / (XY.point (σ u) * XY.point (σ v)))
  have hi (u v) : Integrable (fun σ => w u * w v * T u v σ) ν.toMeasure := by
    have ht : Continuous (T u v) := by unfold T; apply XY.continuous_re.comp; fun_prop
    exact (ht.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have he (σ) : (single x σ * single z σ * conj (smear r w σ ^ 2)).re =
      ∑ u ∈ box (3*r), ∑ v ∈ box (3*r), w u * w v * T u v σ := by
    rw [sq (smear r w σ), smear, Finset.sum_mul_sum]
    simp only [map_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold T XY.re
    rw [← Complex.re_ofReal_mul]
    simp only [single, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul,
      Complex.conj_ofReal, Complex.ofReal_mul]
    exact congrArg Complex.re (by ac_rfl)
  rw [Dipole.realPair_comm, realPair]
  simp only [Pi.pow_apply, Pi.mul_apply, he]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _

private theorem window_bound (hν : Active ν) (hr : 0 < r)
    (hw : Window r w) (x z : Site) :
    (∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), fourPoint ν x z u v) ≤
      (r : ℝ)^6 * realPair ν (smear r w ^ 2) (single x * single z) := by
  have hu (u : Site) (h : u ∈ box (5*r/2)) : w u = (r : ℝ)⁻¹ ^ 3 :=
    le_antisymm (hw.upper u) (hw.lower u h)
  have hs : box (5*r/2) ⊆ box (3*r) := Critical.Cut.box_subset (by omega)
  have hn (u v : Site) : 0 ≤ w u * w v * fourPoint ν x z u v :=
    mul_nonneg (mul_nonneg (hw.nonneg _) (hw.nonneg _)) (nonneg hν _ _ _ _)
  rw [smear_pair]
  calc
    _ = (r : ℝ)^6 * ∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), w u * w v * fourPoint ν x z u v := by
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

private theorem reflected_leg (hν : Active ν) (hR : 0 < R)
    (hx : 3 * (R:ℤ) ≤ x 0) (hz : 3 * (R:ℤ) ≤ z 0) :
    twoPoint ν (axisReflection 0 (4 * (R:ℤ)) x - z) ≤ pointDecayConstant * A ν R := by
  refine (hν.magnetic_order.le_axis_coord _ 0).trans
    ((hν.regular.axial_antitone ?_).trans (Record.Axis.regular_upper hν.regular hR))
  rw [Pi.sub_apply,axisReflection,Function.update_self]
  omega

private theorem far_bound (hν : Active ν) (hR : 0 < R)
    (hx : 3 * (R:ℤ) ≤ x 0) (hz : 3 * (R:ℤ) ≤ z 0) :
    mirrorPair ν 0 (4 * (R : ℤ)) (single x * single z) ≤
      2 * (pointDecayConstant * A ν R)^2 := by
  let T := axisReflection 0 (4 * (R:ℤ))
  have he : mirrorPair ν 0 (4 * (R:ℤ)) (single x * single z) =
      fourPoint ν x z (T x) (T z) := by
    rw [mirrorPair,Normal.axis_mirror,realPair,Bridge.fourPoint]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [XY.re,T,Pi.mul_apply,single,Function.comp_apply,div_eq_mul_inv,
      Circle.coe_mul,Circle.coe_inv_eq_conj]
  have hw : 0 ≤ Bridge.deficit ν x z (T x) (T z) := by
    obtain ⟨β,hβ,rfl⟩ := hν
    exact Bridge.deficit_nonneg hβ.1.le _ _ _ _
  rw [he,two_mul,sq]
  have hn := mul_nonneg pointDecayConstant_pos.le (hν.A_pos hR).le
  exact (sub_nonneg.mp hw).trans (add_le_add
    (mul_le_mul (reflected_leg hν hR hx hx) (reflected_leg hν hR hz hz)
      (hν.twoPoint_nonneg _) hn)
    (mul_le_mul (reflected_leg hν hR hz hx) (reflected_leg hν hR hx hz)
      (hν.twoPoint_nonneg _) hn))

theorem reflection (hν : Active ν) (hr : 0 < r) (hR : 4*r ≤ R)
    (hx : 3 * (R:ℤ) ≤ x 0) (hz : 3 * (R:ℤ) ≤ z 0) (hw : Window r w) :
    (∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), fourPoint ν x z u v)^2 ≤
      (r:ℝ)^12 * M ν r R w * (2 * (pointDecayConstant * A ν R)^2) := by
  have hA : (box (3*r) : Set Site) ⊆ {u | 2 * u 0 ≤ 4 * (R : ℤ)} := by
    intro y hy
    have hu := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy 0)).2
    change 2 * y 0 ≤ 4 * (R : ℤ)
    omega
  have hB : {x,z} ⊆ {u : Site | 4 * (R : ℤ) ≤ 2 * u 0} := by
    rintro y (rfl | (rfl : y = z)) <;> simp only [Set.mem_ofPred_eq] <;> omega
  have hc : Continuous (smear r w ^ 2) := (smear_continuous r w).pow 2
  have hf : Continuous (single x * single z) :=
    (Dipole.Reflection.continuous_single x).mul (Dipole.Reflection.continuous_single z)
  have hl (σ τ : SpinConfiguration 2) (h : Set.EqOn σ τ {x,z}) :
      (single x * single z) σ = (single x * single z) τ := by
    simp only [Pi.mul_apply,single,h (show x ∈ ({x,z} : Set Site) by simp),
      h (show z ∈ ({x,z} : Set Site) by simp)]
  have hh := hν.reflection_sq_le 0 (le_refl (4 * (R:ℤ))) (Finset.finite_toSet _) hA
    ((Set.finite_singleton z).insert x) hB hc (smear_local r w) hf hl
  have hn := hν.mirrorPair_nonneg_left 0 (Finset.finite_toSet _) hA hc (smear_local r w)
  have hm := hh.trans (mul_le_mul_of_nonneg_left (far_bound hν (by omega) hx hz) hn)
  rw [window_norm] at hm
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => nonneg hν _ _ _ _) (window_bound hν hr hw x z) 2).trans ?_
  rw [mul_pow,← pow_mul]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average
