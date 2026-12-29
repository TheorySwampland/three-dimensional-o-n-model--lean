module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-! Nonnegative real functions form a closed cone in complex L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {q : Measure Ω}

/-- The square-integrable functions with nonnegative real values. -/
def positive (q : Measure Ω) : Set (Lp ℂ 2 q) :=
  {x | ∀ᵐ z ∂q, 0 ≤ (x z).re ∧ (x z).im = 0}

theorem positive_closed : IsClosed (positive q) := by
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  filter_upwards [hn,ae_all_iff.mpr hx] with z hz hp
  exact ⟨ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hz) fun i => (hp _).1,
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hz)
      (tendsto_const_nhds.congr fun i => ((hp _).2).symm)⟩

theorem positive_smul {c : ℝ} (hc : 0 ≤ c) {x : Lp ℂ 2 q} (hx : x ∈ positive q) :
    (c : ℂ) • x ∈ positive q := by
  filter_upwards [hx,Lp.coeFn_smul (c : ℂ) x] with z hz h
  rw [h,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨mul_nonneg hc hz.1,by rw [hz.2,mul_zero]⟩

theorem positive_sum {ι : Type*} (s : Finset ι) {x : ι → Lp ℂ 2 q}
    (hx : ∀ i, x i ∈ positive q) : ∑ i ∈ s, x i ∈ positive q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 q] with z hz
    rw [Finset.sum_empty,hz]
    exact ⟨le_rfl,rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [hx i,ih,Lp.coeFn_add (x i) (∑ j ∈ s, x j)] with z h₁ h₂ h
    rw [h,Pi.add_apply,Complex.add_re,Complex.add_im]
    exact ⟨add_nonneg h₁.1 h₂.1,by rw [h₁.2,h₂.2,add_zero]⟩

/-- A function of the cone is represented by a measurable nonnegative function. -/
theorem positive_function {x : Lp ℂ 2 q} (hx : x ∈ positive q) :
    ∃ k : Ω → ℝ, Measurable k ∧ (∀ z, 0 ≤ k z) ∧
      ∃ hk : MemLp (fun z => (k z : ℂ)) 2 q, hk.toLp _ = x := by
  let k (z : Ω) := max 0 (x z).re
  have he : (fun z => (k z : ℂ)) =ᵐ[q] x := by
    filter_upwards [hx] with z hz
    apply Complex.ext
    · exact max_eq_right hz.1
    · exact hz.2.symm
  have hk : MemLp (fun z => (k z : ℂ)) 2 q := (memLp_congr_ae he).mpr (Lp.memLp x)
  exact ⟨k,measurable_const.max (Complex.measurable_re.comp (Lp.stronglyMeasurable x).measurable),
    fun _ => le_max_left _ _,hk,Lp.ext (hk.coeFn_toLp.trans he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
