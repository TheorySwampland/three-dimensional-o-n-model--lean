module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Gate

/-! Exchange the two entries of a finite sum of conditional covariances.
The unit translation primitives have an explicit exponential budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical.Cut (box_subset)
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {s k N n m i j : ℕ} {p : Marginals X} {b : X → A}
    {v z : Site} {f g : Word X s → ℝ}

def jointRow (p : Marginals X) (b : X → A) (hq : ∀ S x, 0 < entries q S x)
    (N : ℕ) (f g : Word X s → ℝ) :=
  predictor (p N) b hq (cov (p N) (terminal b) (placed f N 0) (bulk (8*s) g))

theorem Pairing.row (h : Pairing P p b hq k s N) (f g : Word X s → ℝ) :
    jointRow p b hq N f g = ∑ v ∈ box (8*s), jointTerm p b hq N f g 0 v := by
  rw [jointRow,show bulk (N := N) (8*s) g = (fun x => ∑ v ∈ box (8*s), placed g N v x)
    from rfl,cov_sum,(h.send N).prediction_sum]
  rfl

theorem Pairing.column (h : Pairing P p b hq k s N) (f g : Word X s → ℝ) :
    jointRow p b hq N g f = ∑ v ∈ box (8*s), jointTerm p b hq N f g (-v) 0 := by
  rw [h.row]
  refine sum_bij' (fun v _ => -v) (fun v _ => -v)
    (fun _ hv => neg_inside hv) (fun _ hv => neg_inside hv)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) fun v _ => ?_
  rw [neg_neg,jointTerm,jointTerm,cov_comm]

theorem Pairing.adjacent (h : Pairing P p b hq k s N) (hh : Homogeneous q)
    (hf : ∀ x, |f x| ≤ P.H^16) (hg : ∀ x, |g x| ≤ P.H^16) (hv : v ∈ box (8*s)) :
    NormLE q k (P.err 35) (jointTerm p b hq N f g (-v) 0 -
      translate hh (-v) (jointTerm p b hq N f g 0 v)) := by
  have h₀ : (0:Site) ∈ box (8*s) := Critical.mem_box_norm.mpr (by simp)
  have h₁ := h.recenter hh hf hg (neg_inside hv) hv (by rwa [neg_add_cancel])
  have h₂ := h.recenter hh hf hg h₀ hv (by rwa [zero_add])
  rw [neg_add_cancel] at h₁
  rw [zero_add,Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] at h₂
  have h₃ := h₂.reverse.shift hh (-v)
  rw [map_sub] at h₃
  exact (h₁.chain h₃ h.pos).mono (P.err_plus 34 34)

theorem Pairing.trade (h : Pairing P p b hq k s N) (hh : Homogeneous q)
    (hf : ∀ x, |f x| ≤ P.H^16) (hg : ∀ x, |g x| ≤ P.H^16) {d : ℝ} (hd : 0 < d) :
    ApproxShifts hh hq k d (pathCost d N (P.H^33)) (P.err 36)
      (jointRow p b hq N g f - jointRow p b hq N f g) := by
  let R := fun v => jointTerm p b hq N f g 0 v
  let V := fun v => gated (8*s) v (R v)
  have hV (v) (_ : v ∈ box N) : FixedOn hq N (V v) ∧ NormLE q k (P.H^33) (V v) := by
    by_cases hv : v ∈ box (8*s)
    · rw [show V v = R v from ite_eq_left hv]
      refine ⟨prediction_fixed _ _ _ _,(h.send N).prediction h.pos
        (Moment.uniform _ _ (P.pow_pos 33).le fun x => ?_)⟩
      refine (cov_bound (p N) (terminal b) (P.pow_pos 16).le
        (placed_bound (P.pow_pos _).le hf N 0) (placed_bound (P.pow_pos _).le hg N v) x).trans ?_
      rw [mul_left_comm,← pow_add]
      exact P.increase (by norm_num) _
    rw [show V v = 0 from ite_eq_right hv]
    exact ⟨fun j _ => map_zero _,(NormLE.zero q k).mono (P.pow_pos _).le⟩
  obtain ⟨B,hB,hflow⟩ := displace hh h.order hd hV
  have hle : 8*s ≤ N := by have := h.size; omega
  have hv : displacement hh N V = displacement hh (8*s) R := by
    rw [displacement,displacement]
    refine (sum_subset (box_subset hle) (f := fun v => translate hh (-v) (V v) - V v)
      (fun v _ hv => by simp [V,gated,hv])).symm.trans ?_
    exact sum_congr rfl fun v hv => by simp [V,gated,hv]
  refine ⟨0,B,hB,?_⟩
  rw [zero_smul,zero_add,← hflow,hv,h.column f g,h.row f g,displacement,← sum_sub_distrib,
    ← sum_sub_distrib]
  simp only [R,sub_sub_sub_cancel_right]
  rw [← P.err_next 35]
  exact (NormLE.sum (box (8*s)) h.pos fun v hv => h.adjacent hh hf hg hv).mono
    (mul_le_mul_of_nonneg_right (h.within.lower hle).volume (P.err_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
