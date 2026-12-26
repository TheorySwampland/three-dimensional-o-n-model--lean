module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Log
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale

/-! The small remaining power of the pair radius for orders two and three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint Filter


open Table.Partition (size)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R k d : ℕ}
    {B : Control.Board μ s w R K J} {j : Fin K} {ξ : Record K}
    {f : ℕ → Record K → Prop} {a δ : ℝ}

variable {r : ℕ} {C : Finset (Fin r)} {U : Set ↥(slab s w R)}

structure Room (a v : ℝ) : Prop where
  lower : 0 ≤ scale a v
  upper : scale a v ≤ 1
  square : 162 * scale a v ^ 2 ≤ 1/2

theorem room {κ : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, Room a (pairRadius κ n) := by
  have h : Tendsto (radius κ) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < κ/1000)).comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n => scale a (pairRadius κ n)) atTop (nhds 0) := by
    simpa only [scale,pairRadius,zero_div,mul_zero] using
      ((h.div_const 4).const_mul (32*(a+2)))
  have h₂ := (h₁.pow 2).const_mul 162
  rw [zero_pow two_ne_zero,mul_zero] at h₂
  filter_upwards [eventually_ge_atTop 1,h₁.eventually_le_const zero_lt_one,
    h₂.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn h₃ h₄
  have := pair_pos κ hn
  exact ⟨by unfold scale; positivity,h₃,h₄⟩

theorem small_log (h : Ratio B.T j.val k ξ) (hL : 3 < B.Λ.L) (hJ : 3 ≤ J)
    (ha : 0 ≤ a) (hb : B.inside f a δ j ξ) (hr : Room a B.Λ.v)
    (hlive : ∀ x ∈ U, count B.site x (j.val+1) < B.m)
    (hd : 2 ≤ r) (hd' : r ≤ 3) (e : Fin r) (I : Tag R) :
    size (Cap.logBlock (Cap.relative (B.T.mean j ξ) (B.T.mean k ξ) B.Q (slots U e I)) univ) ≤
      I.width^(δ/2) / 2 := by
  have hw := Real.rpow_nonneg I.width_pos.le (δ/2)
  have hc : #(univ : Finset (Fin r)) ≤ 3 := by simpa using hd'
  refine (log (e := e) hw hr.lower hc
    (fun _ hC hC' => relative h hL hJ ha hb hlive hC' ((card_le_card hC).trans hc) e I)).trans ?_
  simp only [Cap.factor,mem_univ,ite_true,card_univ,Fintype.card_fin]
  have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.lower hr.upper hd)
    (by norm_num : (0:ℝ) ≤ 162)).trans hr.square
  linarith only [mul_le_mul_of_nonneg_left hs hw]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
