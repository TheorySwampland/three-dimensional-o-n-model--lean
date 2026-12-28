module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Decay

/-! The window estimate gives decay at large physical distances
without any relative lattice power. Thus the reflected joint spectrum
already gives a Yukawa mixture. Equality at two positive radii would
then force the entire separated covariance to be Newtonian. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Rigid (line line_order spatial joint_energy spatial_radial)
open Harmonic.Spectrum (Yukawa)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

theorem decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    Tendsto (line Q) atTop (𝓝 0) := by
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  obtain ⟨C,_,hw⟩ := Coulomb.stationary_window hν hS hf hQ
  have ht : Tendsto (fun t : ℝ => (t/2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_div_const two_pos)
  have hu := ((ht.pow 3).add ht).const_mul C
  rw [zero_pow (by decide : (3:ℕ) ≠ 0),zero_add,mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · exact (eventually_gt_atTop 0).mono fun _ hr => (line_order hν hS hf hQ hr le_rfl).1
  exact (eventually_gt_atTop 0).mono fun _ hr => Coulomb.axis_bound hw hm.1 hk hr

theorem mixture (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∃ m : Measure ℝ, Yukawa (spatial Q) m := by
  obtain ⟨_,h⟩ := joint_energy hν hS hf hQ
  exact ⟨_,h.mixture (spatial_radial hν hS hf hQ) (decay hν hS hf hQ)⟩

theorem strict_of_excluded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hn : ∀ c : ℝ, ¬ Coulomb.Newton (Equator.Magnetic.kernel Q) c)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    t * line Q t < s * line Q s := by
  have ht := hs.trans hst
  obtain ⟨m,hm⟩ := mixture hν hS hf hQ
  let F (u x : ℝ) := Real.exp (-(u*x))
  have he (u : ℝ) (hu : 0 < u) : u * line Q u = ∫ x, F u x ∂m := by
    have h : line Q u = (∫ x, F u x ∂m) / u := hm.axis u hu
    rw [h,mul_div_cancel₀ _ hu.ne']
  have hle : F t ≤ᵐ[m] F s := by
    filter_upwards [hm.nonneg] with x hx
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst.le hx))
  rw [he t ht,he s hs]
  refine lt_of_le_of_ne (integral_mono_ae (hm.integrable _ ht) (hm.integrable _ hs) hle) ?_
  intro hh
  have hz : ∀ᵐ x ∂m, x = 0 := by
    filter_upwards [(integral_eq_iff_of_ae_le (hm.integrable _ ht)
      (hm.integrable _ hs) hle).mp hh] with x hx
    have h : t*x = s*x := neg_injective (Real.exp_injective hx)
    exact (mul_eq_zero.mp (show (t-s)*x=0 by rw [sub_mul,h,sub_self])).resolve_left
      (sub_ne_zero.mpr hst.ne')
  apply hn (∫ x, F s x ∂m)
  intro x y hxy
  rw [Coulomb.pair,Equator.Rigid.radial hν hS hf hQ hxy]
  have hu := Collision.radius_pos (sub_ne_zero.mpr hxy)
  apply (eq_div_iff hu.ne').mpr
  rw [mul_comm,he _ hu]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  simp [F,hx]

theorem strict (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hn : HasNonGaussianMarginal Q)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    t * line Q t < s * line Q s :=
  strict_of_excluded hν hS hf hQ (Coulomb.no_coulomb hν hS hf hQ hn) hs hst

def Excluded (ν : Collision.State) (S : LatticeFamily) (f : RealTest) : Prop :=
  ∀ Q ∈ clusterLaws ν S f, 0 < line Q 1 → ∀ c : ℝ,
    ¬ Coulomb.Newton (Equator.Magnetic.kernel Q) c

theorem excluded_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) : Excluded ν S f :=
  fun _ hQ hp => Coulomb.no_coulomb hν hS hf hQ (strict_of_axis hν hS hf ht hQ hp).1

theorem drop (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Excluded ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hp : 0 < line Q 1) : 2 * line Q 2 < line Q 1 := by
  simpa only [one_mul] using strict_of_excluded hν hS hf hQ (ht Q hQ hp) one_pos one_lt_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction
