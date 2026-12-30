module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Clock
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The analytic continuation of a unitary group with positive energy gives
the heat semigroup on its smooth vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter UniqueCFT.Geometry.Wedge UniqueCFT.Diamond.Domain
open Axis.Dilation (Continues)
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {A : TubeAxis H} {W : OneParameterUnitaryGroup H} {v : H}

/-- The heat at imaginary time a. -/
def flame (A : TubeAxis H) (a : ℝ) : H →L[ℂ] H := A.act (vertical a)

private theorem vertical_im {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (vertical a).im := by simpa using ha

omit [CompleteSpace H] in
private theorem orbit_smooth (hv : v ∈ orbit U) :
    ContDiff ℝ ∞ fun t => deriv (fun t => U t v) t := (contDiff_infty_iff_deriv.mp hv).2

omit [CompleteSpace H] in
private theorem moved_energy (hU : Group U) (hv : v ∈ orbit U) (t : ℝ) :
    U t (energy U v) = (-Complex.I) • deriv (fun s => U s v) t := by
  have hd (s : ℝ) : HasDerivAt (fun s => U s v) (deriv (fun s => U s v) s) s :=
    ((mem_orbit.mp hv).differentiable (by simp) s).hasDerivAt
  have h₁ : HasDerivAt (fun s => U t (U s v)) (U t (deriv (fun s => U s v) 0)) 0 :=
    ((U t).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
  have h₂ : HasDerivAt (fun s => U (t + s) v) (deriv (fun s => U s v) t) 0 := by
    have h := hd (t + 0)
    simpa only [add_zero] using h.comp_const_add t 0
  have he : (fun s => U t (U s v)) = fun s => U (t + s) v :=
    funext fun s => (DFunLike.congr_fun (hU.add t s) v).symm
  rw [he] at h₁
  rw [energy,map_smul,h₁.unique h₂]

/-- The heat of the analytic continuation. -/
theorem clock (h : Continues A W) (hU : Group U) (hW : ∀ t v, U t v = W.U t v) :
    Clock U (flame A) where
  add a b ha hb := by
    ext v
    have hz : vertical (a + b) = vertical a + vertical b := by simp [vertical,add_mul]
    rw [flame,hz]
    exact h.add (vertical_im ha) (vertical_im hb) v
  contract a ha := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact A.contract (vertical_im ha) v
  strong v := h.heat_tendsto v
  regular a ha v := by
    rw [mem_orbit]
    have he : (fun t => U t (flame A a v)) = fun t : ℝ => A.act (vertical a + t) v := by
      funext t
      rw [hW,flame,← h.commute (vertical_im ha.le),h.add_real (vertical_im ha.le)]
    rw [he]
    have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h₁ : ContDiffOn ℂ ∞ (fun z => A.act z v) {z : ℂ | 0 < z.im} := (A.upper v).hol.contDiffOn ho
    have h₂ : ContDiff ℝ ∞ fun t : ℝ => vertical a + (t:ℂ) :=
      contDiff_const.add Complex.ofRealCLM.contDiff
    exact (h₁.restrict_scalars ℝ).comp_contDiff h₂ fun t => by simpa using ha
  derivative a ha v hv := by
    have hw : (fun t => U t v) = fun t => W.U t v := funext fun t => hW t v
    have hx : v ∈ W.generatorDomain := by
      have hd := (mem_orbit.mp hv).differentiable (by simp) 0
      rw [hw] at hd
      exact mem_generatorDomain_of_hasDerivAt W hd.hasDerivAt
    have he : energy U v = UniqueCFT.Diamond.Domain.energy W v := by
      rw [energy,UniqueCFT.Diamond.Domain.energy,Complex.inv_I,hw]
    rw [he]
    exact (h.vertical_within hx a ha.le).hasDerivAt (Ici_mem_nhds ha)
  stable v hv := by
    rw [mem_orbit,funext (moved_energy hU hv)]
    exact (orbit_smooth hv).const_smul (-Complex.I)
  commute a ha v hv := by
    have hd : HasDerivAt (fun s => U s v) (deriv (fun s => U s v) 0) 0 :=
      ((mem_orbit.mp hv).differentiable (by simp) 0).hasDerivAt
    have h₁ : HasDerivAt (fun s => flame A a (U s v)) (flame A a (deriv (fun s => U s v) 0)) 0 :=
      ((flame A a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have he : (fun s => flame A a (U s v)) = fun s => U s (flame A a v) := by
      funext s
      rw [hW,hW]
      exact h.commute (vertical_im ha.le) s v
    rw [he] at h₁
    rw [energy,h₁.deriv,energy,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
