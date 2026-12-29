module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Front
import Mathlib.Tactic.Linarith

/-! Translate the finite test to the pivot of a straight front. Its
horizontal support lies beyond the swept band and its lower edge is
negligible under the displacement average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)
open Incidence

variable {S : Finset Sweep.Site → ℝ} {b R e T H A C : ℝ}

def test (R e A : ℝ) := {z : ℂ | A < z.re ∧ z.re < 2*R + A ∧ 0 < z.im ∧ z.im < e}

theorem window_test (R e A : ℝ) : Sweep.Window (test R e A) := by
  refine ⟨(measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_lt measurable_const Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im measurable_const))),?_⟩
  refine (window_room (2*|A| + 2*R + A) e).bounded.subset ?_
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨abs_lt.mpr ⟨by linarith only [h₁,h₂,neg_le_abs A],by linarith only [h₂,abs_nonneg A]⟩,by rwa [abs_of_pos h₃]⟩

theorem fits (hp : 0 < e) (ha : 0 < A) (ht : e/A ≤ 1/100) (hH : e ≤ H) (R : ℝ) :
    test R e A ⊆ U H (Scale.Path.straight (e/A)) := by
  have hu : e/A < Real.pi/2 := by linarith only [ht,Real.two_le_pi]
  have hq := Real.le_tan (div_pos hp ha).le hu
  intro z hz
  have hx := mul_le_mul_of_nonneg_right hq ha.le
  rw [div_mul_cancel₀ _ ha.ne'] at hx
  refine ⟨hz.2.2.1,hz.2.2.2.trans_le hH,lt_of_le_of_lt ?_ hz.1⟩
  rw [Scale.Path.straight,Real.cot_eq_cos_div_sin,← inv_div,← Real.tan_eq_sin_div_cos,
    ← div_eq_mul_inv,div_le_iff₀ ((div_pos hp ha).trans_le hq),mul_comm]
  exact hz.2.2.2.le.trans hx

def cut (T H : ℝ) (n : ℕ × ℕ) := Flux.exhaust (T+H) n

theorem window_cut (T H : ℝ) (n : ℕ × ℕ) : Sweep.Window (cut T H n) := window_strip ..

theorem translate (hs : StripEntropy S b) (ha : 0 < A)
    (hT : 0 < T) (hH : 0 < H) {n : ℕ × ℕ} (hn : 2*A < (n.1:ℝ)+1) :
    south S R e (R+2*A) (n.2-(R+A)) T - south S R e (R+3*A) (n.2-(R+A)) T =
      charge S (Advance.band T 0 A (2*A)) (Incidence.D T 0 A ∩ cut T H n) (test R e A) := by
  let P := lower (R+3*A) (n.2-(R+A)) T ∩ {z : ℂ | z.re ≤ -(R+2*A)}
  let L := lower (R+2*A) (n.2-(R+A)) T
  have hw : Sweep.Window P :=
    ⟨(window_lower ..).measurable.inter (measurableSet_le Complex.measurable_re measurable_const),
      (window_lower ..).bounded.subset inter_subset_left⟩
  have hL : Sweep.Window L := window_lower ..
  have hu : P ∪ L = lower (R+3*A) (n.2-(R+A)) T := by
    ext z
    simp only [P,L,lower,mem_union,mem_inter_iff,mem_ofPred_eq]
    grind
  let q (z : ℂ) := (↑(R+A) : ℂ) + z
  have hq : Front.Rigid q := ⟨↑(R+A),1,fun z => by simp [q]⟩
  have hd : Sweep.Window (Incidence.D T 0 A ∩ cut T H n) :=
    ⟨(Incidence.measurable_D ..).inter (window_cut ..).measurable,
      (window_cut ..).bounded.subset inter_subset_right⟩
  have ht : charge S P L (bar R e) =
      charge S (Advance.band T 0 A (2*A)) (Incidence.D T 0 A ∩ cut T H n) (test R e A) := by
    refine Force.rigid_charge hs.translate hq hw hL (window_bar ..) (Advance.window_band ..)
      hd (window_test ..) (.of_forall fun z => ?_) (.of_forall fun z => ?_) ?_
    · simp only [P,lower,Advance.band,mem_inter_iff,mem_ofPred_eq,mem_Ioo,q,
        Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,zero_mul,sub_zero]
      grind
    · simp only [L,lower,Incidence.D,cut,Flux.exhaust,Flux.slab,strip,mem_inter_iff,
        mem_ofPred_eq,abs_lt,q,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_add,zero_mul,sub_zero]
      grind
    filter_upwards [Front.avoid_im 0] with z hz
    simp only [bar,test,mem_ofPred_eq,abs_lt,q,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_add]
    grind
  rw [← ht,Slot.charge_eq S hw hL (window_bar ..),hu,
    union_comm L,union_comm (lower (R+3*A) _ _) (bar ..)]
  unfold south L
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing
end
