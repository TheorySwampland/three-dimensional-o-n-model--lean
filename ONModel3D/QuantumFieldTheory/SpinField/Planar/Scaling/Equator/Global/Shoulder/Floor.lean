module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Average
import Mathlib.Tactic.Linarith

/-! Trim a moving lower buffer to the old horizontal floor.
The loss is bounded by one fixed-height sweep, with no small
horizontal parameter in its length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Arm.Slot (charge)
variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {s L q W b b' D : ℝ}

namespace Track

def deep (W b L : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < W ∧ -(6*L) < z.im ∧ z.im ≤ b}

theorem window_deep (W b L : ℝ) : Sweep.Window (deep W b L) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    (isClosed_le Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨W+max (6*L) b,?_⟩
  rintro z ⟨hx,hw,hl,hu⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_pos hx]; exact hw.le) (abs_le.mpr
      ⟨(neg_le_neg (le_max_left ..)).trans hl.le,hu.trans (le_max_right ..)⟩))

variable (h : Track L q W f X)
include h

theorem baseClear (ha : Cut f A) (hb : b ≤ -(2*L)) (hl : -(5*L) ≤ b)
    (hs : 0 < s) (hu : s ≤ L/16) (hw : 4*s ≤ W) :
    BaseClear s L W (swept W b L A (2*q) \ swept W b L A (-(1/8)-2*q))
      (swept W b L A (-(1/8)-2*q)) (deep W b L) := by
  have hm := mul_le_mul_of_nonneg_right h.thin h.pos.le
  have hc (z : ℂ) (hx : 0 < z.re) (hy : z.re < W) (hz : b < z.im)
      (hi : z.im < -(3*L/2)) : z ∈ swept W b L A (-(1/8)-2*q) := by
    refine ⟨hx,hy,hz,(ha.shifted _).below z ?_⟩
    linarith only [hi,hm,(abs_le.mp (h.bound z.re)).1,h.pos]
  refine ⟨hs,hu,hw,h.width,?_,?_,?_,fun z hz => hz.2.2.2.trans hb,by grind,?_⟩
  · intro z hz
    have hv : z ∈ swept W b L A (2*q) :=
      hz.elim (fun h' => h'.1) fun h' =>
        ha.mono h.pos W b (by linarith only [h.thick]) h'
    have hz' := (ha.shifted _).above _ hv.2.2.2
    exact ⟨hv.1,hv.2.1,abs_le.mpr ⟨by linarith only [hl,hv.2.2.1,h.pos],
      by linarith only [hz',hm,h.cap z.re,h.pos]⟩⟩
  · exact fun z hz => le_of_not_gt fun hg =>
      hz.2 (hc z hz.1.1 hz.1.2.1 hz.1.2.2.1 hg)
  · exact fun z hx hy hz => hc z hx hy (hb.trans_lt hz)
  exact disjoint_left.mpr fun _ hz hm' => hz.2.2.2.not_gt hm'.2.2.1

theorem bottom_increment (hs : Submodular S) (ht : TranslationInvariant S)
    (ha : Cut f A) (hb : b ≤ -(2*L)) (hl : -(5*L) ≤ b')
    {t : ℝ} (hlo : -(1/8) ≤ t) (hhi : t ≤ 0) :
    gain S X (roof W b A) - gain S X (roof W b' A) ≤
      reading S W b L A (deep W b L) (t+2*q) -
      reading S W b L A (deep W b L) (t-2*q) := by
  let E := shift (t*L) X
  let H := swept W b L A t
  let P := deep W b L
  have he := window_shift h.window (t*L)
  have hh := ha.sweep h.cap W b L t
  have hp := window_deep W b L
  have hv := mul_le_mul_of_nonneg_right hlo h.pos.le
  have hu := mul_nonpos_of_nonpos_of_nonneg hhi h.pos.le
  have h₁ : H ⊆ shift (t*L) (roof W b A) := by
    rintro z ⟨hx,hw,hz,hc⟩
    change z - _ ∈ roof W b A
    simp only [roof,mem_ofPred_eq,Complex.sub_re,sub_zero,Complex.sub_im]
    exact ⟨hx,hw,by linarith only [hz,hu],hc⟩
  have h₂ : shift (t*L) (roof W b' A) ⊆ H ∪ P := by
    intro z hz
    change z - _ ∈ roof W b' A at hz
    simp only [roof,mem_ofPred_eq,Complex.sub_re,sub_zero,Complex.sub_im] at hz
    obtain ⟨hx,hw,hz,hc⟩ := hz
    rcases lt_or_ge b z.im with h'|h'
    · exact Or.inl ⟨hx,hw,h',hc⟩
    exact Or.inr ⟨hx,hw,by linarith only [hz,hv,hl,h.pos],h'⟩
  have sep : Disjoint E P := by
    intro z hz h' u hu
    have hh' := (h.high _ (show u-⟨0,t*L⟩ ∈ X from hz hu)).1
    rw [Complex.sub_im] at hh'
    exact False.elim (by linarith only [hh',hv,hb,(h' hu).2.2.2,h.pos])
  rw [← gain_shift ht h.window (ha.window h.cap W b) (t*L),
    ← gain_shift ht h.window (ha.window h.cap W b') (t*L)]
  refine (sub_le_sub (gain_anti hs he hh (window_shift (ha.window h.cap ..) _) h₁)
    (gain_anti hs he (window_shift (ha.window h.cap ..) _) (hh.union hp) h₂)).trans ?_
  rw [gain_sub S he hh hp sep]
  exact h.bracket hs ha hb (abs_le.mpr ⟨hlo,by linarith only [hhi]⟩) hp hp
    (fun _ hz => hz) (fun _ hz _ _ => hz.2.2.2)

theorem bottom (hs : Submodular S) (ht : TranslationInvariant S) (hd : Allowance S D)
    (hD : 0 ≤ D) (ha : Cut f A) (hb : b ≤ -(2*L)) (hl : -(5*L) ≤ b)
    (hl' : -(5*L) ≤ b') (hs' : 0 < s) (hu : s ≤ L/16) (hw : 4*s ≤ W) :
    gain S X (roof W b A) - gain S X (roof W b' A) ≤ 64*q*(D*(L/s)^2) := by
  have hp := window_deep W b L
  have hm := ha.read_mono h.cap hs h.pos hp (W := W) (b := b)
    (fun _ hz _ _ => hz.2.2.2)
  have hq : -(1/8)-2*q ≤ 2*q := by linarith only [h.thick]
  have hfee := hd (hu.trans (by linarith only [h.pos] : L/16 ≤ L))
    ((ha.sweep h.cap ..).sdiff (ha.sweep h.cap ..)) (ha.sweep h.cap ..) hp
    (h.baseClear ha hb hl hs' hu hw).ramp
  rw [← ha.read_sub h.cap S h.pos W b hp hq] at hfee
  have hout := Average.neg (B := D*(L/s)^2) (C := 0) (D := gain S X (roof W b A) - gain S X (roof W b' A))
    h.thick (by linarith only [h.thin] : 4*q ≤ 1/8) (by positivity)
    (hm.monotoneOn _) hfee (fun x hx => by
      rw [zero_add]
      exact h.bottom_increment hs ht ha hb hl' (neg_le_neg hx.2) (neg_nonpos.mpr hx.1))
  rwa [zero_add,show 8*(q/(1/8)) = 64*q by ring] at hout

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
