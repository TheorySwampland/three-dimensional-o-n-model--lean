module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Jet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Finite combinations of predictions and their arrays of translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {P : Precision} {k N n i j : ℕ} {X Y Z : Hilbert q}

theorem Turn.sum {I : Type} (s : Finset I) (hk : 0 < k) (hs : (s.card:ℝ) ≤ P.H)
    {V : I → Hilbert q} (h : ∀ t ∈ s, Turn P hh hq k N i (V t)) :
    Turn P hh hq k N (i+1) (∑ t ∈ s, V t) := by
  unfold Turn at h
  choose! R hR hr using h
  refine ⟨fun v => ∑ t ∈ s, R t v,fun v hv => ⟨fun m hm => ?_,?_⟩,?_⟩
  · rw [map_sum]
    exact sum_congr rfl fun t ht => (hR t ht v hv).1 m hm
  · exact (NormLE.sum s hk fun t ht => (hR t ht v hv).2).mono
      ((mul_le_mul_of_nonneg_right hs (P.pow_pos _).le).trans_eq (pow_succ' _ _).symm)
  have he : displacement hh N (fun v => ∑ t ∈ s, R t v) =
      ∑ t ∈ s, displacement hh N (R t) := by
    simp only [displacement,map_sum,← sum_sub_distrib]
    exact sum_comm
  rw [he,← sum_sub_distrib]
  exact (NormLE.sum s hk hr).mono
    ((mul_le_mul_of_nonneg_right hs (P.err_nonneg _)).trans_eq (P.err_next _))

theorem Turn.smul {c : ℝ} (hx : Turn P hh hq k N i X) (hc : |c| ≤ 1) :
    Turn P hh hq k N i (c • X) := by
  obtain ⟨R,hR,he⟩ := hx
  refine ⟨fun v => c • R v,fun v hv => ⟨fun m hm => ?_,?_⟩,?_⟩
  · rw [map_smul,(hR v hv).1 m hm]
  · exact NormLE.mono (Tier.lp_smul (hR v hv).2 c) (mul_le_of_le_one_left (P.pow_pos _).le hc)
  have ha : displacement hh N (fun v => c • R v) = c • displacement hh N R := by
    simp only [displacement,map_smul,smul_sum,smul_sub]
  rw [ha,← smul_sub]
  exact NormLE.mono (Tier.lp_smul he c) (mul_le_of_le_one_left (P.err_nonneg _) hc)

variable {W : Type} [Fintype W] {p : Law (Word W N)} {b : W → A}

theorem Image.prediction_smul (h : Image p (table q hq (box N)) (terminal b))
    (c : ℝ) (F : Word W N → ℝ) :
    predictor p b hq (c • F) = c • predictor p b hq F := by
  have he : poster p (table q hq (box N)) (terminal b) (c • F) =
      c • poster p (table q hq (box N)) (terminal b) F := by
    funext y
    obtain ⟨x,rfl⟩ := h.surj y
    rw [Pi.smul_apply,← h.expect,← h.expect,expect_smul,smul_eq_mul]
  simp only [predictor,he,← Meet.Correction.expand_apply,map_smul]

theorem Image.prediction_bound (h : Image p (table q hq (box N)) (terminal b))
    (hk : 0 < k) {F : Word W N → ℝ}
    (hf : Moment p k (P.err i) (Balance.expect p (terminal b) F)) :
    NormLE q k (P.err i) (predictor p b hq F) := by
  rw [predictor]
  refine Moment.expand (hp := hq) ?_ hk
  rw [← h.moment]
  rw [funext (h.expect F)] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
