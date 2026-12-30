module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.InformationCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Uniform information against a whole exterior patch. The
first window is bounded in scaled coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay

open Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open scoped Topology

theorem cost_of_gap {b : ℕ → Length.Band} {l : Filter ℕ} {N : ℕ → ℝ} {a : ℕ → Finset Sweep.Site}
    {Q : Light.Patch} {R d : ℝ} (_hz : Tendsto (fun i => N i * Thermal.m (b i)) l (𝓝 0))
    (hN : Tendsto N l atTop) (hd : 0 < d)
    (ω : ℕ → Circle × ℂ)
    (ha : ∀ᶠ i in l, ∀ x ∈ a i, ‖position (ω i) x‖ ≤ N i * R)
    (hQ : ∀ᶠ i in l, ∀ᶠ n in atTop, Q i n ⊆ Equator.Plane.layer n ∧
      ∀ x ∈ a i, ∀ y ∈ Q i n, N i*d ≤ ‖position (ω i) x - position (ω i) y‖) :
    ∃ C : ℝ, ∀ᶠ p in Light.mesh l, Patch.cost b (fun i _ => a i) Q p ≤ C := by
  have h := drift_input Current.bounded_twist
  obtain ⟨D,c,_,_,he⟩ := Region.estimate h.block h.amplitude (show (0:ℝ) < 1 by norm_num)
  let r := max d R
  refine ⟨c*(r/d)^2+1,Light.eventually_mesh.mpr ?_⟩
  filter_upwards [ha,hQ,hN.eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_ge_atTop (D/d))] with i hi hQi h₀ hD
  have h₁ := mul_pos h₀ hd
  have h₂ := mul_le_mul_of_nonneg_left (show d ≤ r from le_max_left ..) h₀.le
  have h₃ := (div_le_iff₀ hd).mp hD
  filter_upwards [Equator.Plane.Limit.eventually_layer (a i),hQi,
    he (b i) _ _ h₁ h₃ h₂ 0 (ω i) (a i)] with n hn hQn hb
  have hs : Disjoint (a i) (Q i n) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hz := hQn.2 x hx x hy
    rw [sub_self,norm_zero] at hz
    exact h₁.not_ge hz
  have hm := hb (a i) (Q i n) ∅ (Finset.Subset.refl _) hQn.1 (Finset.empty_subset _)
    (by simp) (by simp) (by
      intro x hx
      rw [sub_zero]
      exact (hi x hx).trans ((mul_le_mul_of_nonneg_left (show R ≤ r from le_max_right ..)
        h₀.le).trans (by linarith only [h₂,h₁]))) (by
      intro x hx y hy
      refine le_trans ?_ (hQn.2 x hx y hy)
      unfold Equator.Rim.gap Equator.Rim.ρ
      linarith only [h₁])
  rw [mul_div_mul_left _ _ h₀.ne'] at hm
  exact ((Patch.limit b (A := fun i _ => a i) (C := Q) i n hs hn hQn.1).eventually_lt_const
    (hm.trans_lt (lt_add_one _))).mono fun _ hk => hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay
end
