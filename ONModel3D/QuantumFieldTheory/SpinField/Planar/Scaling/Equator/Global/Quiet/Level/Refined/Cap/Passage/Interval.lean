module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Stream
public import UniqueCFT.Entropy.WordIntrinsic
import Mathlib.Tactic.Positivity

/-! The stretched exponential slit estimate passes to a subinterval of algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

theorem interval
    (h : SlitBound B Ω P Q E t) (hP : P ≤ L) (hQ : R ≤ Q)
    (hL : Approximable L) (hR : Approximable R) (hi : L ≤ R) :
    SlitBound B Ω L R E t := by
  refine ⟨h.one,hL,hR,hi,h.apart.mono hQ le_rfl,?_⟩
  intro Y hY s hs hn F hf hF
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hs) 6)).trans
    (h.bound Y hY s hs hn F hf hF)
  by_cases hv : Y Ω = 0
  · rw [hv,Read.Mix.gain_zero,Read.Mix.gain_zero]
  have ha := h.separate hF
  have hx := norm_direction hv
  unfold gain Read.Mix.value
  rw [← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hf.mutual_mono hx hQ ha)
    (hf.mutual_mono hx hP (ha.mono le_rfl (hi.trans hQ)))) (sq_nonneg _)

theorem Charge.empty (h : Stream B Ω X x C)
    (he : ∀ y : H, ‖y‖ = 1 → chargeAt y P Q E = 0) : Charge P Q E X x := by
  refine ⟨by rw [he x h.unit]; exact ENNReal.zero_ne_top,
    fun n => by rw [he _ (h.units n)]; exact ENNReal.zero_ne_top,?_⟩
  rw [he x h.unit]
  exact tendsto_const_nhds.congr fun n => congrArg ENNReal.toReal (he _ (h.units n)).symm

theorem Charge.scalar (h : Stream B Ω X x C)
    (hi : Apart E E) (ha : Apart E Q) : Charge P Q E X x := by
  apply Charge.empty h
  intro y hy
  apply le_antisymm _ bot_le
  refine chargeAt_le fun F hf hl => ?_
  have hv := hf.mutual_le_twice hy (ha.mono hl le_rfl)
  rw [Parity.scalar_entropy hy hf (hi.mono hl hl),mul_zero] at hv
  exact (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hv.trans (mutual_nonneg hy F P)))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
