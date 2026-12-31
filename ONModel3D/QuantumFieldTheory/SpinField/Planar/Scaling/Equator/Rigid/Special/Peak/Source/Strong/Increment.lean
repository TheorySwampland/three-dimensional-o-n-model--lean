module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The additive increment of a correction does not depend on the
hole. Compare two calibrations on the same auxiliary hole to obtain
its exact limit. Integer apertures suffice for all later choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

theorem increment (h : Reference.Calibration u F a φ) {s : ℝ} {v : ℕ → ℝ}
    (hv : Tendsto v u (𝓝 s)) :
    Tendsto (fun i => Reference.increment (F i) (a i) (v i)) u
      (𝓝 (s * Reference.shiftValue φ 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b,hx,hy⟩ := ((h.coefficient s v hv _ (half_pos hε)).and
    (h.coefficient 0 (fun _ => 0) tendsto_const_nhds _ (half_pos hε))).exists
  filter_upwards [hx,hy] with i hi hj
  rw [zero_mul,add_zero] at hj
  have he := (dist_sub_sub_le ..).trans_lt (add_lt_add hi hj)
  rwa [Reference.coefficient_delta,add_sub_cancel_left,add_halves] at he

theorem growth (hd : Deformation.Drift φ) :
    ∃ J : ℕ, ∃ M ≥ (1:ℝ), ∀ j : ℕ, J ≤ j → |φ j| ≤ M*exp j := by
  have hi := ((hd 1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).abs
  let A := |1 * Reference.shiftValue φ 1|+1
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hi.eventually_le_const (lt_add_one _))
  let M := |φ J| + A
  refine ⟨J,M,by unfold M A; linarith only [abs_nonneg (φ J),abs_nonneg (1 * Reference.shiftValue φ 1)],?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have hp : |φ J| ≤ M := le_add_of_nonneg_right ha.le
    exact hp.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hp)
      (one_le_exp (Nat.cast_nonneg _)))
  | succ j hj ih =>
    have hu : |φ (j+1) - φ j| ≤ A := hJ j hj
    have hh : A ≤ M*exp j := (le_add_of_nonneg_left (abs_nonneg (φ J))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (Nat.cast_nonneg _)))
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
      (show 0 ≤ M*exp j by unfold M; positivity)
    rw [Nat.cast_succ,exp_add]
    linarith only [hu,hh,ih,he,abs_sub_abs_le_abs_sub (φ (j+1)) (φ j)]

theorem corrections (h : Reference.Calibration u F a φ) (hd : Deformation.Drift φ)
    (hH : 0 ≤ H) :
    ∃ J : ℕ, ∃ D ≥ (1:ℝ), ∀ j : ℕ, J ≤ j → ∀ {v : ℕ → ℝ} {s : ℝ},
      Tendsto v u (𝓝 s) → |s| ≤ H →
      ∀ᶠ i in u, |(F i).coefficient (exp (-j)) (v i) / a i| ≤ D * exp j := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (h.coefficient 0 (fun _ => 0) tendsto_const_nhds 1 one_pos))
  obtain ⟨N,M,hM,hm⟩ := growth hd
  let A := H * |Reference.shiftValue φ 1| + 2
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨max J N,M+A,hM.trans (le_add_of_nonneg_right ha),?_⟩
  intro j hj v s hv hs
  obtain ⟨hj',hn⟩ := max_le_iff.mp hj
  filter_upwards [hJ j hj',(increment h hv).abs.eventually_le_const (lt_add_one _)] with i hi hu
  rw [Real.dist_eq,zero_mul,add_zero] at hi
  rw [abs_mul] at hu
  rw [← Reference.coefficient_delta _ _ (exp (-j))] at hu
  have he := mul_le_mul_of_nonneg_right hs (abs_nonneg (Reference.shiftValue φ 1))
  have hh := le_mul_of_one_le_right ha (one_le_exp (Nat.cast_nonneg j))
  rw [add_mul]
  unfold A at *
  generalize (F i).coefficient (exp (-j)) (v i) / a i = b at *
  generalize (F i).coefficient (exp (-j)) 0 / a i = c at *
  linarith only [hi.le,hu,he,hm j hn,hh,abs_sub_abs_le_abs_sub b c,
    abs_sub_abs_le_abs_sub c (φ j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
