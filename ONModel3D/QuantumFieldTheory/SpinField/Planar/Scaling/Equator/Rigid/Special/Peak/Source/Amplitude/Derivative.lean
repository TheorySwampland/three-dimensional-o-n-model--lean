module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Affine
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real gain for the entire family implies a derivative
gain at a fixed proportion of the separation. The additive
vacuum is independent of the derivative parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Optics (window)
open Expansion (affine response curve Schedule)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H U J : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ} {g : Control}

def ceiling (S : Frame.Shell ν B g) (Q : Schedule ν B) (U H J : ℝ) :=
  max (max 1 (Q.ceiling (U^2))) (max Q.error (realPrice Q S U H J * Q.M^2))

theorem derivative_price (S : Frame.Shell ν B g) (Q : Schedule ν B) (U H J : ℝ) :
    ∃ D : ℝ, ∀ {G : Frame} (he : G.ν = ν) {a l q x : ℝ} {z : Site}
      {f L : Point 2 → ℝ} {y : Point 2},
      Q.σ = S.σ → y ≠ 0 → ‖y‖ ≤ 2 →
      Expansion.Line G (he.symm ▸ Q) a l q x (width S y) l l z f f L →
      l ≤ width S y ^ (Expansion.power (S.σ/2)) →
      (∀ t : ℝ, |t| ≤ 1/2 → |response G a l l z f f L t - vacuum U y| ≤
        realPrice Q S U H J * width S y ^ (-5+S.σ/2)) →
      Expansion.Taylor (D * width S y ^ (-5+(S.σ/2)/2))
        (fun t => response G a l l z f f L t - vacuum U y) := by
  obtain ⟨A,_,hh⟩ := Expansion.transfer (half_pos S.holder.1)
  let K := ceiling S Q U H J
  refine ⟨Expansion.price (A*K) (2*(Q.M+Q.M)),?_⟩
  intro G he a l q x z f L y hσ hy hy' hi hl hr
  subst ν
  refine hh hi (by rw [hσ]) hl (vacuum_price (width_pos S hy) (width_small S hy').2.1 U)
    ((le_max_left ..).trans (le_max_left ..))
    ((le_max_right ..).trans (le_max_left ..))
    ((le_max_left ..).trans (le_max_right ..)) ?_
  intro t ht
  refine (mul_le_mul_of_nonneg_right (hr t ht) (sq_nonneg Q.M)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) (rpow_pos_of_pos (width_pos S hy) _).le

theorem derivative (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2) (S : Frame.Shell ν (2*B) g)
    (hc : Near.Bound S 1 J U A φ) (hJ : 0 < J)
    (hB : 0 < B) (hH : 1 ≤ H) :
    ∃ K ≥ (0:ℝ), ∀ {f L : Point 2 → ℝ} {y : Point 2},
      Input B H f L y → y ≠ 0 → ‖y‖ ≤ 2 →
        |Cloud.compactPair A φ f L 0 y - vacuum U y| ≤ K*‖y‖^(-5+(S.σ/2)/2) ∧
        |deriv (curve A φ f f L y) 0| ≤ K*‖y‖^(-5+(S.σ/2)/2) := by
  obtain ⟨Q,hσ,hQ⟩ := prices h A hρ S hB hH
  obtain ⟨D,hD⟩ := derivative_price S Q U H J
  let K := |realPrice Q S U H J| + |D|
  have hp := half_pos S.fraction.1
  refine ⟨K * (S.μ/2)^(-5+(S.σ/2)/2),mul_nonneg (by unfold K; positivity)
    (rpow_pos_of_pos hp _).le,?_⟩
  intro f L y hf hy hy'
  have hv := varying h A hρ hB hf hy
  have ht (t : ℝ) (ht : |t| ≤ 1/2) :
      Tendsto (fun i => lattice F a l f L y i t - vacuum U y)
        u (𝓝 (curve A φ f f L y t - vacuum U y)) := by
    exact (hv t (abs_le.mp ht) (fun _ => t)
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,
        Eventually.of_forall fun _ => abs_le.mp ht⟩)).sub_const _
  have hl := hQ hf hy hy'
  have hr := real_bound h A hρ S hc hJ Q hB hf hy hy' hl
  have hw := width_pos S hy
  have he : ∀ᶠ i in u, Expansion.Taylor (D * width S y ^ (-5+(S.σ/2)/2))
      (fun t => lattice F a l f L y i t - vacuum U y) := by
    filter_upwards [hl,hr,h.hole.eventually_le_const
      (rpow_pos_of_pos hw (Expansion.power (S.σ/2)))] with i hi hj hk
    exact hD (h.setup.state i) hσ hy hy' hi hk hj
  have hd := (Expansion.Taylor.limit (g := fun t => curve A φ f f L y t - vacuum U y)
    he ht).1.2.1
  rw [deriv_sub_const] at hd
  have hn : (0:ℝ) ≤ K := by unfold K; positivity
  rw [mul_assoc K,← mul_rpow hp.le (norm_nonneg _)]
  constructor
  · have hz : |curve A φ f f L y 0 - vacuum U y| ≤
        realPrice Q S U H J * width S y ^ (-5+S.σ/2) :=
      le_of_tendsto (ht 0 (by norm_num)).abs (hr.mono fun _ hi => hi 0 (by norm_num))
    simp only [curve,zero_div,affine,zero_smul,add_zero] at hz
    exact hz.trans (mul_le_mul
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (rpow_le_rpow_of_exponent_ge hw (width_small S hy').2.2 (by linarith only [S.holder.1]))
      (rpow_pos_of_pos hw _).le hn)
  exact hd.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (rpow_pos_of_pos hw _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
