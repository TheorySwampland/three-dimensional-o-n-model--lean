module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control

/-! The interior lower average comparison uses the empty background
in the same finite two-visit estimate. The external radius is
retained also when the incoming response vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q : I → ℝ} {T : Finset I} {a x : I} {d B : ℝ}

omit [DecidableEq I] in
theorem plain (g : Graph I E) (q : I → ℝ) {x : I} (hx : q x = 1) (y : I) :
    response g q y x = Real.sqrt (q y) * Switch.background g (g.weaken q) 1 x y := by
  rw [response_comm,response,hx,Real.sqrt_one,one_mul,Switch.background,one_mul,
    XY.fourier_one,div_one]

theorem mean (hq : ∀ z ∈ T, q z = 1) (hx : q x = 1)
    (hd : 0 < d) (hb : 0 ≤ B)
    (hl : ∀ z ∈ T, d ≤ response g q x z)
    (hu : ∀ w ∈ T, ∑ z ∈ T, response g q w z ≤ B) (a : I) :
    d * (∑ z ∈ T, response g q a z) ≤ 4 * B * response g q a x := by
  let K := Switch.background g (g.weaken q) 1
  have ht := Window.finite_weighted g (g.weaken_nonneg q) 1
    (by rw [XY.fourier_one]; exact one_pos) x a
  have he (j i : I) (hi : q i = 1) (hj : q j = 1) : response g q j i = K i j := by
    rw [plain g q hi,hj,Real.sqrt_one,one_mul]
  have hh := ht.cancel (Switch.background_nonneg g (g.weaken_nonneg q) 1) T hd hb
    (fun z hz => (hl z hz).trans_eq ((response_comm g q x z).trans (he _ _ hx (hq _ hz)))) (by
      intro w hw
      refine le_trans (le_of_eq ?_) (hu w hw)
      exact Finset.sum_congr rfl fun z hz => (he _ _ (hq _ hz) (hq _ hw)).symm)
  have hsum : (∑ z ∈ T, response g q a z) = Real.sqrt (q a) * ∑ z ∈ T, K z a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => plain g q (hq _ hz) a
  rw [hsum,plain g q hx,mul_left_comm d,mul_left_comm (4*B)]
  exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {L R : ℕ}
    {S : Finset ↥Λ} {r : ↥Λ → ℝ} {z : ↥Λ}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem free_mean (hν : IsFreeBoundaryState betaChi ν)
    (hr : r ≤ 1) (hS : ∀ j ∈ S, r j = 1) (hz : r z = 1)
    (hL : 0 < L) (hR : 0 < R) (hd : 0 < d)
    (hl : ∀ j ∈ S, d * boxDensity ν R ≤ response G r z j)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, j.val-i.val ∈ box (L*R)) (a : ↥Λ) :
    d / (4 * Critical.slidingConstant * L^2) * (∑ j ∈ S, response G r a j) ≤
      (R:ℝ)^3 * response G r a z := by
  have hp := boxSum_pos hν R
  have hs := Critical.slidingConstant_pos
  have h := mean hS hz (mul_pos hd (boxDensity_pos hν hR))
    (show 0 ≤ Critical.slidingConstant * L^2 * boxSum ν R by positivity)
    hl (fun i hi => (sum_response_le hν hr i (hdiam i hi)).trans
      (NearLeg.box_multiple hν hR hL)) a
  rw [boxDensity] at h
  field_simp at h ⊢
  linarith only [h]

omit [DecidableEq I] in
theorem enlarged_row (T S : Finset I) (a : I) {V : ℝ}
    (hv : 0 < V) (hd : 0 < d) (hc : V ≤ T.card)
    (h : ∀ x ∈ T, d * (∑ y ∈ S, response g q a y) ≤ V * response g q a x) :
    ∑ y ∈ S, response g q a y ≤ (1/d) * ∑ x ∈ T, response g q a x := by
  have hn : 0 ≤ d * ∑ y ∈ S, response g q a y :=
    mul_nonneg hd.le (Finset.sum_nonneg fun _ _ => response_nonneg _ _ _ _)
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  have hu := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hc hn).trans hs) hv
  rwa [one_div,le_inv_mul_iff₀ hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
