module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Rapidity.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Weight
import Mathlib.Tactic.Linarith

/-! Transfer an exponential estimate near zero to a bounded interval of
real rapidities, using the joined charts and the weighted disc bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Filter

private theorem real_coordinates (a : ℝ) :
    (cosine (a:ℂ)).re = Real.cosh a ∧ (sine (a:ℂ)).re = 0 := by
  obtain ⟨hc,hs,_,_⟩ := coordinates (a:ℂ)
  simpa only [Complex.ofReal_re,Complex.ofReal_im,Real.cos_zero,Real.sin_zero,mul_one,mul_zero]
    using And.intro hc hs

theorem continuation {ε A : ℝ} (he : 0 < ε) (he' : ε < 1) (hA : 1 < A) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {s δ : ℝ}, 1 ≤ s → s ≤ 1+σ → 0 < δ →
      (∀ a : ℝ, |a| ≤ A → s*|(sine (a:ℂ)).im| ≤ (cosine (a:ℂ)).re) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ {k : ℝ}, 0 < k → k ≤ γ → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ N : ℕ in atTop, ∀ F G : Bool → Chart,
          (∀ e, Face s (F e)) → (∀ d, Face s (G d)) → Consistent δ N F G →
          (∀ z w : ℂ, (1-ε)*s ≤ z.re-s*|w.im| →
            ‖F false z w‖ ≤ Real.exp (-(N:ℝ)*((1-ε)*k))) →
          ∀ a : ℝ, |a| ≤ A →
            ‖F false (cosine (a:ℂ)) (sine (a:ℂ))‖ ≤ C*Real.exp (-(N:ℝ)*((1-ε)*((1-ε)*k))) := by
  obtain ⟨r,hr,hr₁,hnear⟩ := near he he'
  obtain ⟨L,hAL,hweighted⟩ := weighted hr (hr₁.trans hA) he
  have hL := hA.trans hAL
  obtain ⟨τ,hτ,hframe⟩ := frame (show 1 < L+1 by linarith only [hL])
  refine ⟨min τ (ε/4),lt_min hτ (by positivity),?_⟩
  intro s δ hs hs₁ hδ
  have hsτ : s ≤ 1+τ := hs₁.trans (add_le_add_right (min_le_left _ _) 1)
  have hsε : s ≤ 1+ε/4 := hs₁.trans (add_le_add_right (min_le_right _ _) 1)
  have hfit : Fits L s := hframe s hs hsτ
  have haxis (a : ℝ) (ha : |a| ≤ A) : ‖(a:ℂ)‖ ≤ A := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using ha
  constructor
  · intro a ha
    have hCa : 0 < (cosine (a:ℂ)).re := by rw [(real_coordinates a).1]; exact Real.cosh_pos _
    have hC : 1/4 ≤ |(cosine (a:ℂ)).re| := by
      rw [abs_of_pos hCa,(real_coordinates a).1]
      exact (by norm_num : (1/4:ℝ) ≤ 1).trans (Real.one_le_cosh _)
    have haL : ‖(a:ℂ)‖ ≤ L+1 := (haxis a ha).trans (by linarith only [hAL])
    simpa only [abs_of_pos hCa] using ((hfit (a:ℂ) haL).2.1 hC).le
  obtain ⟨ρ,γ,hρ,_,hγ,hjoin⟩ := join hL hs hδ hfit
  refine ⟨γ,hγ,?_⟩
  intro k hk hkγ
  let ρ' := min ρ (r/4)
  let b := (1-ε)*k
  have hρ' : 0 < ρ' := lt_min hρ (by positivity)
  have hρr : ρ' < r/2 := (min_le_right _ _).trans_lt (by linarith only [hr])
  have hb : 0 < b := mul_pos (sub_pos.mpr he') hk
  have hbγ : b ≤ γ := (mul_le_of_le_one_left hk.le (by linarith only [he] : 1-ε ≤ 1)).trans hkγ
  obtain ⟨C,hC,hweighted'⟩ := hweighted hρ' hρr hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hjoin] with N hN F G hF hG hFG hsmall
  obtain ⟨f,hread,hbound,hpatch⟩ := hN F G hF hG hFG
  have h₁ (z : ℂ) (hz : ‖z‖ ≤ L+ρ') : ‖f z‖ ≤ 1 :=
    hbound z (hz.trans (add_le_add_right (min_le_left _ _) L))
  have h₂ (z : ℂ) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ Real.exp (-(N:ℝ)*b) := by
    obtain ⟨hpos,hm⟩ := hnear z hz
    rw [hread z hpos]
    exact hsmall _ _ (hm s hs hsε)
  have h₃ (z : ℂ) (_ : r < ‖z‖) (hz : ‖z‖ < L) :
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball z (2*ρ')) ∧
        ∀ w ∈ Metric.closedBall z ρ', ‖f w-g w‖ ≤ Real.exp (-(N:ℝ)*b) := by
    obtain ⟨g,hg,herr⟩ := hpatch z hz
    refine ⟨g,hg.differentiableOn,fun w hw => ?_⟩
    refine (herr w (Metric.closedBall_subset_closedBall (min_le_left _ _) hw)).trans ?_
    exact Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hbγ (Nat.cast_nonneg N)])
  intro a ha
  have haf : |(sine (a:ℂ)).re| < (cosine (a:ℂ)).re := by
    rw [(real_coordinates a).1,(real_coordinates a).2,abs_zero]
    exact Real.cosh_pos _
  rw [← hread (a:ℂ) haf]
  exact hweighted' N f h₁ h₂ h₃ (a:ℂ) (haxis a ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
