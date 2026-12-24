module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import all ONModel3D.StatisticalMechanics.ExternalField.Decay.Rotation

/-! Exchanging the axis of a field with an orthogonal axis in a pair of spins
costs at most the magnetization. The rotation of the two axes turns the
difference into a row of the transverse two-point function, and a bounded
reading of the other components does not enlarge it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram LeeYang
open Slab (act act_eq kernel kernel_eq kernel_ward profile profile_free continuous_act)
open LayerBridge.Capacity (turn Changes variation mean_const_mul hasDerivAt_turn_coord mean_neg mean_sub
  mean_const mean_add)
open ExternalField.Decay (continuous_coord abs_coord_le generator_apply mean_pair_nonneg torque
  changes_graphAction continuous_torque graphAction continuous_graphAction)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i k : Fin N} {u v : E → I} {J : E → ℝ}
  {h : I → ℝ} {g : (I → Spin N) → ℝ} {G : ℝ}


/-- A reading which sees neither the rotation nor the signs of the axis `k`. -/
structure IsBlind (i k : Fin N) (g : (I → Spin N) → ℝ) : Prop where
  cont : Continuous g
  fixed : ∀ (t : ℝ) (σ : I → Spin N), g (turn k i (fun _ => 1) t σ) = g σ
  sign : ∀ (ε : I → ℤˣ) (σ : I → Spin N), g (FixedCenter.Large.Sign.flip k ε σ) = g σ

/-- A bounded reading does not enlarge the two-point function of the axis `k`. -/
theorem abs_mean_pair_le [DecidableEq I] (hik : i ≠ k) (hJ : ∀ e, 0 ≤ J e) (hg : IsBlind i k g)
    (hG : ∀ σ, |g σ| ≤ G) (x y m : I) :
    |mean (act i u v J h) (fun σ => (σ x).val i * g σ * ((σ y).val k * (σ m).val k))| ≤
      G * kernel i k u v J h y m := by
  let F (σ : I → Spin N) := (σ x).val i * g σ
  let P (σ : I → Spin N) := (σ y).val k * (σ m).val k
  have hF : Continuous F := (continuous_coord x i).mul hg.cont
  have hP : Continuous P := (continuous_coord y k).mul (continuous_coord m k)
  have hb (σ : I → Spin N) : |F σ| ≤ G := by
    rw [abs_mul]
    exact (mul_le_mul (abs_coord_le x i σ) (hG σ) (abs_nonneg _) zero_le_one).trans_eq (one_mul G)
  have hs (ε : I → ℤˣ) (σ : I → Spin N) : F (FixedCenter.Large.Sign.flip k ε σ) = F σ := by
    simp only [F, hg.sign, FixedCenter.Large.Sign.flip_other ε σ x hik]
  have hH := continuous_act (N := N) i u v J h
  have h1 := mean_pair_nonneg (u := u) (v := v) (A := 0) hJ (profile_free (h := h) hik)
    (fun _ => rfl) y m (φ := fun σ => G - F σ) (continuous_const.sub hF) (fun ε σ => by rw [hs])
    (fun σ => sub_nonneg.mpr (abs_le.mp (hb σ)).2)
  have h2 := mean_pair_nonneg (u := u) (v := v) (A := 0) hJ (profile_free (h := h) hik)
    (fun _ => rfl) y m (φ := fun σ => G + F σ) (continuous_const.add hF) (fun ε σ => by rw [hs])
    (fun σ => by linarith only [(abs_le.mp (hb σ)).1])
  rw [← act_eq] at h1 h2
  have hGP : Continuous fun σ => G * P σ := continuous_const.mul hP
  have hFP : Continuous fun σ => F σ * P σ := hF.mul hP
  have e1 : mean (act i u v J h) (fun σ => (G - F σ) * P σ) =
      G * kernel i k u v J h y m - mean (act i u v J h) (fun σ => F σ * P σ) := by
    refine Eq.trans ?_ ((mean_sub _ hGP hFP hH).trans (congrArg (· - _) (mean_const_mul _ P G)))
    exact congrArg _ (funext fun σ => sub_mul _ _ _)
  have e2 : mean (act i u v J h) (fun σ => (G + F σ) * P σ) =
      G * kernel i k u v J h y m + mean (act i u v J h) (fun σ => F σ * P σ) := by
    refine Eq.trans ?_ ((mean_add _ hGP hFP hH).trans (congrArg (· + _) (mean_const_mul _ P G)))
    exact congrArg _ (funext fun σ => add_mul _ _ _)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h3 := h2.trans_eq e2
    change -(G * kernel i k u v J h y m) ≤ mean (act i u v J h) (fun σ => F σ * P σ)
    linarith only [h3]
  · have h3 := h1.trans_eq e1
    change mean (act i u v J h) (fun σ => F σ * P σ) ≤ G * kernel i k u v J h y m
    linarith only [h3]

/-- The rotation of the axes `i` and `k` at all sites. -/
theorem mean_exchange_eq (hik : i ≠ k) (hg : IsBlind i k g) (x y : I) :
    mean (act i u v J h) (fun σ => ((σ x).val i * (σ y).val i - (σ x).val k * (σ y).val k) * g σ) =
      ∑ m, h m * mean (act i u v J h) (fun σ => (σ x).val i * g σ * ((σ y).val k * (σ m).val k)) := by
  let F (σ : I → Spin N) := (σ x).val i * (σ y).val k * g σ
  have hF : Continuous F := ((continuous_coord x i).mul (continuous_coord y k)).mul hg.cont
  have hc : Changes k i (fun _ => 1) F
      (fun σ => -(((σ x).val i * (σ y).val i - (σ x).val k * (σ y).val k) * g σ)) := by
    intro t σ
    have h1 := hasDerivAt_turn_coord k i i (fun _ => 1) t σ x
    have h2 := hasDerivAt_turn_coord k i k (fun _ => 1) t σ y
    rw [generator_apply hik.symm, ite_eq_left rfl] at h1
    rw [generator_apply hik.symm, ite_eq_right hik.symm, ite_eq_left rfl] at h2
    simp only [F, hg.fixed]
    refine ((h1.mul h2).mul_const (g σ)).congr_deriv ?_
    ring
  have hd := changes_graphAction (u := u) (v := v) (J := J) (f := fun _ => 1) (A := 0) hik.symm
    (profile_free (h := h) hik) (fun _ => rfl)
  have hcur (σ : I → Spin N) : LayerBridge.Capacity.current u v J k i (fun _ => 1) σ = 0 := by
    simp [LayerBridge.Capacity.current]
  have hG : Continuous fun σ : I → Spin N =>
      -(((σ x).val i * (σ y).val i - (σ x).val k * (σ y).val k) * g σ) :=
    ((((continuous_coord x i).mul (continuous_coord y i)).sub
      ((continuous_coord x k).mul (continuous_coord y k))).mul hg.cont).neg
  have hv := variation (D := fun σ => -LayerBridge.Capacity.current u v J k i (fun _ => 1) σ +
      torque k i (profile i h) 0 (fun _ => 1) σ)
    (G := fun σ => -(((σ x).val i * (σ y).val i - (σ x).val k * (σ y).val k) * g σ))
    (continuous_graphAction u v J (profile i h) 0)
    ((LayerBridge.Capacity.continuous_current u v J k i _).neg.add continuous_torque) hF hG hd hc
  rw [mean_neg, neg_inj, ← act_eq] at hv
  refine hv.trans ?_
  have hs := ExternalField.Decay.mean_combine (continuous_act (N := N) i u v J h) h (fun _ => 0)
    (fun m σ => (σ x).val i * g σ * ((σ y).val k * (σ m).val k))
    (fun m σ => (σ x).val i * g σ * ((σ y).val k * (σ m).val k))
    (fun m => ((continuous_coord x i).mul hg.cont).mul ((continuous_coord y k).mul (continuous_coord m k)))
    (fun m => ((continuous_coord x i).mul hg.cont).mul ((continuous_coord y k).mul (continuous_coord m k)))
  simp only [zero_mul, add_zero] at hs
  rw [← hs]
  congr 1
  funext σ
  simp only [hcur, neg_zero, zero_add, torque, profile, ite_true, Pi.zero_apply, mul_zero, zero_mul,
    sub_zero, one_mul, F, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The difference of the two axes is bounded by the magnetization. -/
theorem abs_mean_exchange_le (hik : i ≠ k) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (hg : IsBlind i k g) (hG : ∀ σ, |g σ| ≤ G) (x y : I) :
    |mean (act i u v J h)
        (fun σ => ((σ x).val i * (σ y).val i - (σ x).val k * (σ y).val k) * g σ)| ≤
      G * mean (act i u v J h) (fun σ => (σ y).val i) := by
  classical
  rw [mean_exchange_eq hik hg, kernel_ward hik, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul, abs_of_nonneg (hh m), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_mean_pair_le hik hJ hg hG x y m) (hh m)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
