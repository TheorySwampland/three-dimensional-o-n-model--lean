module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit bound on all later dyadic exclusions permits a uniform starting scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

open Refined.Dyadic (bad bad_measure bad_of_near)

private def hits (K : Finset (ℂ × ℝ)) (n : ℕ) :=
  ⋃ m : ℕ, ⋃ i ∈ K, bad i.2 (n+m)

theorem avoid (hK : ∀ i ∈ K, 0 < i.2 ∧ i.2 ≤ R) (hR : 0 ≤ R)
    (hu : u + 1/100 ≤ 2) (hl : 1 ≤ u)
    (hc : (K.card:ℝ)*(R+2)*64*(1/4)^n < 1/100)
    {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, P t) :
    ∃ t ∈ Ioo u (u+1/100), P t ∧
      ∀ j ≥ n, ∀ i ∈ K, ∀ k : ℕ, 0 < k → step t j < 1 →
        step t j ^4 ≤ |i.2-k*step t j| := by
  let A : ℝ := K.card * ((R+2)*32*(1/4)^n)
  have ha : 0 ≤ A := by unfold A; positivity
  have hm (m : ℕ) :
      volume (⋃ i ∈ K, bad i.2 (n+m)) ≤ ENNReal.ofReal (A*(1/4)^m) := by
    have he (i) (hi : i ∈ K) :
        volume (bad i.2 (n+m)) ≤ ENNReal.ofReal ((R+2)*32*(1/4)^(n+m)) := by
      refine (bad_measure (hK i hi).1 _).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [(hK i hi).2]) (by positivity)
    refine (measure_biUnion_finset_le (μ := volume) K (fun i => bad i.2 (n+m))).trans
      ((Finset.sum_le_sum he).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply le_of_eq
    congr 1
    unfold A
    rw [pow_add]
    ring
  have he : volume (hits K n) < volume (Ioo u (u+1/100)) := by
    refine lt_of_le_of_lt ((measure_iUnion_le _).trans (tsum_le_tsum hm)) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _),
      tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),Real.volume_Ioo]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith only : 0 < u+1/100-u)).mpr
    unfold A
    linarith only [hc,show 0 ≤ (K.card:ℝ)*(R+2)*64*(1/4)^n by positivity]
  by_contra h
  apply he.not_ge
  apply measure_mono_ae
  filter_upwards [hP] with t ht hI
  by_contra hn
  apply h
  refine ⟨t,hI,ht,?_⟩
  rintro j hj i hi k hk hs
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact le_of_not_gt fun hx => hn (mem_iUnion.mpr ⟨m,mem_iUnion₂.mpr ⟨i,hi,
    bad_of_near (show t ∈ Ioo (1:ℝ) 2 from ⟨hl.trans_lt hI.1,hI.2.trans_le hu⟩) hs hk hx⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
