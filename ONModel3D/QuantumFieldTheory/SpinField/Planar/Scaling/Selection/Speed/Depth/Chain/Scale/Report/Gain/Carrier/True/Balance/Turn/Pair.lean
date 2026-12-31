module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Sum

/-! Exchange two finite rows after comparison with a common translated word. The two rows may have different exterior cutoffs. -/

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
variable {W : Type} [Fintype W] {p : Law (Word W N)} {p' : Law (Word W n)}
    {b : W → A} {F G : Word W N → ℝ} {f : Word W n → ℝ} {v : Site} {l a m : ℕ}

theorem Turn.pair {R C : Site → Hilbert q} (hh : Homogeneous q)
    (hk : 0 < k) (hn : l ≤ N) (hw : Within P l)
    (hf : ∀ v ∈ box l, FixedOn hq N (R v))
    (hr : ∀ v ∈ box l, NormLE q k (P.H^i) (R v))
    (hc : ∀ v ∈ box l, NormLE q k (P.err i) (C (-v) - translate hh (-v) (R v))) :
    Turn P hh hq k N (i+1) ((∑ v ∈ box l, R v) - ∑ v ∈ box l, C v) := by
  let V := fun v => gated l v (R v)
  have hV (v) (_ : v ∈ box N) : FixedOn hq N (V v) ∧ NormLE q k (P.H^(i+1)) (V v) := by
    by_cases hv : v ∈ box l
    · rw [show V v = R v from ite_eq_left hv]
      exact ⟨hf v hv,(hr v hv).mono (P.pow_mono (Nat.le_succ _))⟩
    rw [show V v = 0 from ite_eq_right hv]
    exact ⟨fun _ _ => map_zero _,(NormLE.zero q k).mono (P.pow_pos _).le⟩
  have hv : displacement hh N V = displacement hh l R := by
    rw [displacement,displacement]
    refine (sum_subset (box_subset hn) (f := fun v => translate hh (-v) (V v) - V v)
      (fun v _ hv => by simp [V,gated,hv])).symm.trans ?_
    exact sum_congr rfl fun v hv => by simp [V,gated,hv]
  have he : ∑ v ∈ box l, C v = ∑ v ∈ box l, C (-v) :=
    sum_bij' (fun v _ => -v) (fun v _ => -v)
      (fun _ h => neg_inside h) (fun _ h => neg_inside h)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) fun _ _ => by rw [neg_neg]
  have ht : Turn P hh hq k N (i+1) ((∑ v ∈ box l, C v) - ∑ v ∈ box l, R v) := by
    refine ⟨V,hV,?_⟩
    rw [hv,he,displacement,← sum_sub_distrib,← sum_sub_distrib]
    simp only [sub_sub_sub_cancel_right]
    exact (NormLE.sum (box l) hk hc).mono
      ((mul_le_mul_of_nonneg_right hw.volume (P.err_nonneg _)).trans_eq (P.err_next _))
  simpa only [neg_sub] using ht.neg

theorem Image.adjacent (h : Image p (table q hq (box N)) (terminal b))
    (h' : Image p' (table q hq (box n)) (terminal b))
    (hh : Homogeneous q) (hk : 0 < k)
    (h₀ : StatisticalMechanics.move 0 (box n) ⊆ box N)
    (hv : StatisticalMechanics.move (-v) (box n) ⊆ box N)
    (he : Moment p k (P.err i) (fun x => Balance.expect p (terminal b) F x -
      Balance.expect p' (terminal b) f (crop h₀ x)))
    (he' : Moment p k (P.err i) (fun x => Balance.expect p (terminal b) G x -
      Balance.expect p' (terminal b) f (crop hv x))) :
    NormLE q k (P.err (i+1))
      (predictor p b hq G - translate hh (-v) (predictor p b hq F)) := by
  have h₁ := h.align h' hh hv hk he'
  have h₂ := h.align h' hh h₀ hk he
  rw [Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] at h₂
  have h₃ := h₂.reverse.shift hh (-v)
  rw [map_sub] at h₃
  exact (h₁.chain h₃ hk).mono (by simpa only [max_self] using P.err_plus i i)

theorem Image.omit_outer (h : Image p (table q hq (box N)) (terminal b))
    (hk : 0 < k) (hl : l ≤ a) (hw : Within P a)
    {R : Site → Word W N → ℝ}
    (hr : ∀ v ∈ box a, v ∉ box l → Moment p k (P.err i) (Balance.expect p (terminal b) (R v))) :
    NormLE q k (P.err (i+1)) ((∑ v ∈ box a, predictor p b hq (R v)) -
      ∑ v ∈ box l, predictor p b hq (R v)) := by
  rw [← sum_sdiff_eq_sub (box_subset hl)]
  have hc : ((box a \ box l).card:ℝ) ≤ P.H :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hw.volume
  exact (NormLE.sum _ hk fun v hv =>
    h.prediction_bound hk (hr v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)).mono
      ((mul_le_mul_of_nonneg_right hc (P.err_nonneg i)).trans_eq (P.err_next _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
