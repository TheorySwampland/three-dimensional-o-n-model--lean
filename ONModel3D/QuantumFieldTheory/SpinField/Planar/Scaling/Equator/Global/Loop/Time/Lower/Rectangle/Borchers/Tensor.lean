module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Tensoring two upper half-plane axes on the completed Hilbert tensor product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Filter UniformSpace
open Splitting
open UniqueCFT.Diamond.Domain (TubeAxis UpperBound)
open scoped Topology TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rep_norm_le (a b : H →L[ℂ] H) : ‖rep a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (rep a b).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (rep a b).continuous.norm (continuous_const.mul continuous_norm)
  | ih x =>
    rw [rep,ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
    exact (TensorProduct.mapL a b).le_of_opNorm_le (TensorProduct.norm_mapL_le a b) x

private theorem tensor_contract (D E : TubeAxis H) {z : ℂ} (hz : 0 ≤ z.im) (u : Product H) :
    ‖rep (D.act z) (E.act z) u‖ ≤ ‖u‖ := by
  have hD : ‖D.act z‖ ≤ 1 := (D.act z).opNorm_le_bound zero_le_one
    fun x => (D.contract hz x).trans_eq (one_mul _).symm
  have hE : ‖E.act z‖ ≤ 1 := (E.act z).opNorm_le_bound zero_le_one
    fun x => (E.contract hz x).trans_eq (one_mul _).symm
  refine ((rep (D.act z) (E.act z)).le_of_opNorm_le ?_ u).trans_eq (one_mul _)
  exact (rep_norm_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul hD hE (norm_nonneg _) zero_le_one)

private theorem tensor_finite (D E : TubeAxis H) (u : H ⊗[ℂ] H) :
    DifferentiableOn ℂ (fun z => rep (D.act z) (E.act z) (u : Product H)) {z : ℂ | 0 < z.im} ∧
      ContinuousOn (fun z => rep (D.act z) (E.act z) (u : Product H)) {z : ℂ | 0 ≤ z.im} := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    let B := TensorProduct.mkL ℂ H H
    let L : (H ⊗[ℂ] H) →L[ℂ] Product H := Completion.toComplL
    have he :
        (fun z => rep (D.act z) (E.act z) ((x ⊗ₜ[ℂ] y) : Product H)) =
          fun z => L (B (D.act z x) (E.act z y)) := by
      funext z
      exact rep_pair _ _ x y
    rw [he]
    exact ⟨L.differentiable.comp_differentiableOn
        ((B.differentiable.comp_differentiableOn (D.upper x).hol).clm_apply (E.upper y).hol),
      L.continuous.comp_continuousOn
        ((B.continuous.comp_continuousOn (D.upper x).cont).clm_apply (E.upper y).cont)⟩
  | add x y hx hy =>
    have he :
        (fun z => rep (D.act z) (E.act z) ((x+y : H ⊗[ℂ] H) : Product H)) =
          (fun z => rep (D.act z) (E.act z) (x : Product H)) +
          (fun z => rep (D.act z) (E.act z) (y : Product H)) := by
      funext z
      simp only [Completion.coe_add,map_add,Pi.add_apply]
    rw [he]
    exact ⟨hx.1.add hy.1,hx.2.add hy.2⟩

theorem tensor_upper (D E : TubeAxis H) (x : Product H) :
    UpperBound (fun z => rep (D.act z) (E.act z) x) ‖x‖ := by
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe x)
  choose u hu using hv
  have hx : Tendsto (fun n => (u n : Product H)) atTop (𝓝 x) := by
    simpa only [hu] using hlim
  have h : TendstoUniformlyOn (fun n z => rep (D.act z) (E.act z) (u n : Product H))
      (fun z => rep (D.act z) (E.act z) x) atTop {z : ℂ | 0 ≤ z.im} := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn z hz
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact (tensor_contract D E hz _).trans_lt (by simpa only [dist_eq_norm] using hn)
  have hopen := h.mono
    (show {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} from
      fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz).le)
  exact ⟨hopen.tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun n => (tensor_finite D E (u n)).1)
      (isOpen_lt continuous_const Complex.continuous_im),
    h.continuousOn (Eventually.of_forall fun n => (tensor_finite D E (u n)).2).frequently,
    fun _ hz => tensor_contract D E hz x⟩

def tensorAxis (D E : TubeAxis H) : TubeAxis (Product H) where
  act z := rep (D.act z) (E.act z)
  upper x := tensor_upper D E x

def identityAxis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : TubeAxis H where
  act _ := 1
  upper x := by
    change UpperBound (fun _ => x) ‖x‖
    exact ⟨differentiableOn_const x,continuousOn_const,fun _ _ => le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
