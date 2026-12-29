module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Jump
import Mathlib.Tactic.Linarith

/-! The two physical radii are fixed while the aperture varies.
Admissibility of this power average uses a lower bound at that
single pair of radii. No bound uniform in a moving time is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Set Real

variable {M U : ℝ → ℝ → ℝ → ℝ} {B p L t u x : ℝ}

private def hold (M : ℝ → ℝ → ℝ → ℝ) (t u : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun b _ _ => M b t u

private theorem sector (h : Potential.Sector M U B) (t u : ℝ) :
    Potential.Sector (hold M t u) (hold U t u) B :=
  ⟨h.positive,fun _ _ => h.monotone t u,fun _ _ => h.integrable t u,
    fun b hb _ _ => h.mean b hb t u⟩

private theorem inner (h : Potential.Sector M U B) (hp : 0 < p)
    (hm : Measurable (fun b => M b t u)) (hl : ∀ b ∈ Ioc 0 B, L ≤ M b t u) :
    Potential.Inner (hold M t u) (Potential.Power.law p) B := by
  let _ := Potential.Power.probability hp
  refine ⟨Potential.Power.support p,?_,?_⟩
  · intro b hb _ _
    refine (integrable_const (|L| + |M b t u|)).mono'
      (hm.comp (measurable_id.const_mul b)).aestronglyMeasurable ?_
    filter_upwards [Potential.Power.support p] with z hz
    have hz' := mul_le_of_le_one_right hb.1.le hz.2
    have hi : b*z ∈ Ioc 0 B := ⟨mul_pos hb.1 hz.1,hz'.trans hb.2⟩
    change ‖M (b*z) t u‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith only [hl _ hi,neg_le_abs L,abs_nonneg (M b t u)]
    · linarith only [h.order t u hi hb hz',le_abs_self (M b t u),abs_nonneg L]
  intro b hb _
  refine ⟨fun _ => M b t u - L,integrable_const _,Eventually.of_forall fun _ _ _ _ _ => ?_⟩
  filter_upwards [Potential.Power.support p] with z hz
  exact sub_le_sub_left (hl _ ⟨mul_pos hb.1 hz.1,
    (mul_le_of_le_one_right hb.1.le hz.2).trans hb.2⟩) _

theorem fixed (h : Potential.Sector M U B) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hm : Measurable (fun b => M b t u)) (hl : ∀ b ∈ Ioc 0 B, L ≤ M b t u)
    (hx : exp x < B) :
    Integrable (fun z => U (exp x*z) t u - U (exp x*z/2) t u) (Potential.Power.law p) ∧
      p * (M (exp x) t u - mix p (fun b => M b t u) x) ∈
        Icc 0 (4 * Potential.Power.Jump.cost U p (exp x) t u) := by
  let _ := Potential.Power.probability hp
  have hi := inner h hp hm hl
  have hf := sector h t u
  have hv : exp x ∈ Ioc 0 B := ⟨exp_pos _,hx.le⟩
  have hv' : exp x/2 ∈ Ioc 0 B :=
    ⟨half_pos hv.1,(half_le_self hv.1.le).trans hv.2⟩
  refine ⟨?_,mul_nonneg hp.le (sub_nonneg.mpr ?_),?_⟩
  · have ha := Potential.Power.Jump.integrable hf hp hi hv 0 0
    have hb := Potential.Power.Jump.integrable hf hp hi hv' 0 0
    simpa only [hold,div_mul_eq_mul_div] using ha.sub' hb
  · have he := integral_mono_ae (hi.integrable _ hv 0 0)
      (integrable_const (μ := Potential.Power.law p) (M (exp x) t u)) (by
        filter_upwards [Potential.Power.support p] with z hz
        have hh := mul_le_of_le_one_right hv.1.le hz.2
        exact h.order t u ⟨mul_pos hv.1 hz.1,hh.trans hv.2⟩ hv hh)
    simpa only [integral_const,probReal_univ,one_smul,mix,hold] using he
  exact Potential.Power.price_le_jump hf hp hp' hi (hm.comp measurable_snd) hx 0 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
