module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Pressure
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Result

/-! Use conditional variational inequalities with a common reference pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


open Five.Path (gap radial massSum)
variable {d : V → ℝ}

theorem gain_nonneg (hf : Weight d (f d)) (hd : Box d) (he : ∀ w, P.common d w ≤ f d w) :
    0 ≤ P.gain f d := by
  have h := variation hd (base_weight P.u P.v P.J d) hf (U := fun _ => 0) continuousOn_const
    (fun w _ => by rw [Real.exp_zero,mul_one]; exact he w)
  rwa [(base_weight P.u P.v P.J d).const hd] at h

theorem angular_nonneg (s : E → ℝ) (hd : Box d) : 0 ≤ P.angular s d := by
  let Q := {P with s := s}
  exact P.gain_nonneg (f := Q.positive) (plus_weight _ _ P.ferro _ _) hd (Q.common_le _)

theorem local_test (hd : Box d) (hf : Weight d (f d)) (hg : Weight d (g d))
    {U : (V → ℝ) → ℝ} (hc : Continuous U)
    (h : ∀ w ∈ Set.Icc 0 d, f d w * Real.exp (U w) ≤ g d w) :
    avg d (f d) U + P.gain f d ≤ P.gain g d := by
  have h₁ := variation hd hf hg hc.continuousOn h
  have hb := (base_weight P.u P.v P.J d).mass_pos hd
  change 0 < mass d (P.common d) at hb
  unfold gain
  rw [Real.log_div (hf.mass_pos hd).ne' hb.ne',Real.log_div (hg.mass_pos hd).ne' hb.ne']
  rw [Real.log_div (hg.mass_pos hd).ne' (hf.mass_pos hd).ne'] at h₁
  linarith only [h₁]

theorem gap_cont : Continuous (Function.uncurry (gap (V := V))) := by
  unfold Function.uncurry gap
  fun_prop

theorem radial_cont : Continuous (Function.uncurry (radial (V := V))) := by
  unfold Function.uncurry radial four
  fun_prop

theorem first_local [DecidableEq V] {D t : ℝ} (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t) (hd : Box d) (a : ℝ) :
    a * avg d (P.positive d) (gap d) ≤ P.gain (P.test gap a) d + D*t^2*Fintype.card V := by
  let B := D*t^2*Fintype.card V
  have hp := plus_weight P.u P.v P.ferro P.s d
  have hc : Continuous (fun w => a * gap d w) := continuous_const.mul (Path.gap_cont _)
  have he := P.local_test (f := P.positive) (g := P.test gap a) hd hp
    (P.test_weight gap_cont a d) (U := fun w => a * gap d w - B) (hc.sub continuous_const)
    (fun w hw => by
      apply (mul_le_mul_of_nonneg_right (Path.plus_le hd hn ht hs w hw) (Real.exp_pos _).le).trans
      rw [mul_assoc,← Real.exp_add,show D*t^2*Fintype.card V+(a*gap d w-B) = a*gap d w by
        unfold B; ring]
      exact le_rfl)
  rw [hp.sub (U := fun w => a * gap d w) (W := fun _ => B) hd hc.continuousOn continuousOn_const,
    avg_mul,hp.const hd] at he
  have hn' := P.gain_nonneg (f := P.positive) hp hd (P.common_le d)
  dsimp [B,positive] at he hn' ⊢
  linarith only [he,hn']

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
