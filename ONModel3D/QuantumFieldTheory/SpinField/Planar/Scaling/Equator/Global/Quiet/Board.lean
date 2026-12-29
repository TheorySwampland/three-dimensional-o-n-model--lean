module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
import Mathlib.Tactic.Linarith

/-! The dyadic cover of the curved history uses only horizontal
margins. Its single jump lies strictly between the two shoulders. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step (Frame)
open Arm.Slot.Step.Apron

variable {S : Finset Sweep.Site → ℝ} {m : Shoulder.Form} {α N a c : ℝ}

private theorem horizontal {f : ℝ → ℝ} {x d L b : ℝ}
    (h : ∀ t ∈ Icc (-d) d, f (x+t) = b) (hd : 0 ≤ d) :
    Shoulder.Regular m 0 L d f x := by
  cases m with
  | affine =>
    refine ⟨0, by norm_num, fun t ht => ?_⟩
    have hx := h 0 ⟨neg_nonpos.mpr hd,hd⟩
    rw [add_zero] at hx
    rw [h t ht,hx,zero_mul,add_zero]
  | curved =>
    refine ⟨fun _ => 0, fun _ _ => by simp, fun s hs t ht => ?_⟩
    simp [h s hs,h t ht]

private theorem board_eq (S : Finset Sweep.Site → ℝ) (N a c : ℝ) :
    (board N a c).reading S =
      Shoulder.fee S (Shoulder.box ⟨-(3*a/4),0⟩ (3*a/4) (2*(3*a/2)))
        (board N a c).band {z | z.im < roof a c (-z.re)} := by
  have hz : Shoulder.box ⟨-(3*a/4),0⟩ (3*a/4) (2*(3*a/2)) = (board N a c).zone := by
    rw [zone_eq]
    ext z
    simp only [Shoulder.box,court,mem_ofPred_eq,sub_zero,abs_lt]
    constructor
    · rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hx,hx',hy,hy']
    rintro ⟨hx,hx',hy,hy'⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx,hx',hy,hy']
  rw [hz,Shoulder.fee_eq,Frame.reading,Frame.lower,Frame.upper]
  congr 2
  · ext z
    simp only [mem_inter_iff,mem_ofPred_eq,graph_eq]
    simp [Frame.y,board,Arm.Slot.Step.rise]
  ext z
  simp only [mem_sdiff,mem_inter_iff,mem_ofPred_eq,graph_eq,not_lt]
  simp [Frame.y,board,Arm.Slot.Step.rise]

theorem boards (h : Shoulder.Estimate S m α) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ N a c : ℝ,
      0 < N → 0 < a → a/N ≤ 1/1024 → 128*(a/N) ≤ η →
      c ∈ Icc 0 (4*gap N a) → (board N a c).reading S ≤ C * (128*(a/N))^α := by
  obtain ⟨η,C,hη,hC,hf⟩ := h 0 (1/32) le_rfl ⟨by norm_num,le_rfl⟩
  refine ⟨η,C,hη,hC,?_⟩
  intro N a c hN ha hl hu hc
  let f := fun x => roof a c (-x)
  have hm : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_id.neg measurable_const)
      measurable_const measurable_const
  have hcut : Shoulder.Cut f {z | z.im < f z.re} :=
    ⟨measurableSet_lt Complex.measurable_im (hm.comp Complex.measurable_re),
      fun _ h => h, fun _ h => le_of_lt h⟩
  rw [board_eq]
  refine hf ⟨by positivity,hu⟩ ?_ hcut ⟨Frame.window_band _ (window_graph ..),?_⟩
  · refine ⟨by positivity, by linarith only [ha],by linarith only [ha],?_,?_,?_⟩
    · intro x _
      simp only [f,roof,sub_zero]
      split
      · rw [abs_zero]; positivity
      rw [abs_of_nonneg hc.1]
      linarith only [hc.2,gap_le hN ha hl,ha]
    · apply horizontal (b := c) _ (by positivity)
      intro t ht
      exact ite_eq_right (not_lt.mpr (by dsimp; linarith only [ht.2,ha]))
    apply horizontal (b := 0) _ (by positivity)
    intro t ht
    exact ite_eq_left (by dsimp; linarith only [ht.1,ha])
  intro z hz
  have h₁ := hz.2.1
  have h₂ := hz.2.2
  change |(board N a c).y z - (board N a c).graph ((board N a c).x z)| <
    (board N a c).e at h₂
  rw [graph_eq] at h₂
  constructor
  · simp only [Frame.x,board,Arm.Slot.Step.along,abs_lt] at h₁
    rw [abs_le]
    constructor <;> dsimp <;> linarith only [h₁.1,h₁.2,ha]
  simp only [Frame.y,board,Arm.Slot.Step.rise,sub_zero] at h₂
  apply h₂.le.trans
  rw [gap,show 128*(a/N)*(3*a/2) = 192*a^2/N by ring]
  exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg a]) hN.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
