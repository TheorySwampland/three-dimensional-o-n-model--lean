module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Accuracy

/-! Private sine coins approximate a smooth probability table in value
and first derivative on a prescribed box. The global first derivative
bound is chosen before specifying the box or the accuracy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open UniqueCFT.Report (Law)
open Recovery.Letter
open Recovery.Letter.Harmonic (rule trial estimate)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {T : (I → ℝ) → Law A} {L R ε : ℝ}

theorem approximate (hL : 0 ≤ L)
    (h : ∀ a, Noise.Control (fun x => (T x).mass a) L ∧
      ∀ x, ‖fderiv ℝ (fun z => (T z).mass a) x‖ ≤ L)
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ (n : ℕ) (s : ℝ), 0 < n ∧ 0 < s ∧
      (∀ a x, ‖fderiv ℝ (fun z => (rule T n s z).mass a) x‖ ≤ Fintype.card I * L) ∧
      ∀ (x : I → ℝ), ‖x‖ ≤ R → ∀ a, |(rule T n s x).mass a - (T x).mass a| ≤ ε ∧
        ‖fderiv ℝ (fun z => (rule T n s z).mass a) x -
          fderiv ℝ (fun z => (T z).mass a) x‖ ≤ ε := by
  let k := (Fintype.card I:ℝ)
  let C := L*k + k*((k+2)*L) + 1
  have hC : 0 < C := by unfold C k; positivity
  let d := ε/C
  have hd : 0 < d := div_pos hε hC
  have small (b : ℝ) (hb : b ≤ C) : b*d ≤ ε :=
    (mul_le_mul_of_nonneg_right hb hd.le).trans_eq (mul_div_cancel₀ _ hC.ne')
  obtain ⟨n,s,hn,hs,hg,hx⟩ := accuracy hR hd
  refine ⟨n,s,hn,hs,derivative_bound hn hs hL (fun a => ⟨(h a).1.diff,(h a).2⟩),?_⟩
  intro x hxr a
  obtain ⟨hm,hc⟩ := hx x hxr
  constructor
  · refine (value_error (h a).1.diff (h a).2 x n s).trans
      ((mul_le_mul_of_nonneg_left hm hL).trans ?_)
    rw [← mul_assoc]
    exact small _ ((le_add_of_nonneg_right (by unfold k; positivity)).trans
      (le_add_of_nonneg_right zero_le_one))
  · have hr : 0 ≤ (k+2)*L*d := by unfold k; positivity
    refine (norm_estimate hn hr _ _ _ (direction T hn hs a x)
      (column_error (h a).1 (h a).2 hs hg x hm hc)).trans ?_
    rw [← mul_assoc]
    exact small _ ((le_add_of_nonneg_left (by unfold k; positivity)).trans
      (le_add_of_nonneg_right zero_le_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
