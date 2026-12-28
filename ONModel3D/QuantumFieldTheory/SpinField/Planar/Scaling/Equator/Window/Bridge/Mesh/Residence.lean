module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The odd separated-charge estimate controls time on an arbitrary
subset of a translated cube. The graph is never divided by its
two-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response_le_twoPoint)
open NonGaussian.Bridge.Occupation
open NonGaussian.NearLeg (Scale MarkedLaw)
open NonGaussian.Encounter (cube)
open NonGaussian.Relative (clock)

variable {m L R : ℕ} {U ρ θ C H Q B : ℝ} {o : Site}
    {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem marked (hν : IsFreeBoundaryState betaChi ν) (hm : Odd m) (a b : ↥Λ)
    {f : Site → ↥Λ} (hf : ∀ z ∈ S, (f z).val = z)
    (hB : 0 ≤ B) (hg : twoPoint ν (b.val-a.val) ≤ B)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ R → SeparatedCharge ν a.val b.val S m l
      (B * ((l:ℝ)^(-ρ))^m)) :
    MarkedLaw (law G a b) (clock f).w S m R ρ B := by
  refine ⟨fun _ _ => time_measurable _, fun _ _ => time_bound _, ?_, ?_⟩
  · intro x _
    refine le_trans (integral_mono_of_nonneg
      (.of_forall fun t => pow_nonneg (time_bound (f x) t).1 m)
      (integrable_const (1:ℝ)) (.of_forall fun t =>
        pow_le_one₀ (time_bound (f x) t).1 (time_bound (f x) t).2)) ?_
    rw [integral_const,smul_eq_mul,mul_one,total_real]
    exact (response_le_twoPoint hν le_rfl a b).trans hg
  intro l hl hl' t ht ht'
  refine free_odd hν a b (fun i => f (t i)) hm (fun i => ?_) ?_ (by positivity) (hd l hl hl')
  · rw [hf (t i) (ht i)]
    exact ht i
  intro i j hij
  rw [hf _ (ht i),hf _ (ht j)]
  exact ht' hij

theorem price_change {c r n : ℝ} (hr : 0 < r) (hn : 0 ≤ n) (m : ℕ)
    (ρ θ Q U H : ℝ) :
    c * ((Q * (r^ρ * U)^m * H) * (n^θ)^m) * r^((3-(ρ+3*θ))*m) =
      c * Q * H * ((n/r^3)^θ * (r^3*U))^m := by
  have h : r^ρ * r^(3-(ρ+3*θ)) = r^3 / (r^3)^θ := by
    rw [← Real.rpow_add hr,← Real.rpow_natCast_mul hr.le,
      show ρ+(3-(ρ+3*θ)) = 3-(↑(3:ℕ):ℝ)*θ by norm_num; ring,
      Real.rpow_sub hr]
    simp
  rw [Real.rpow_mul_natCast hr.le,Real.div_rpow hn (by positivity)]
  calc
    _ = c * Q * H * (n^θ * (r^ρ * r^(3-(ρ+3*θ))) * U)^m := by ring
    _ = _ := by rw [h]; ring

theorem residence (hν : IsFreeBoundaryState betaChi ν) (s : Scale m (ρ+3*θ) L C)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hm : Odd m) (hR : 0 < R) (hS : S ⊆ cube o (3*R))
    (a b : ↥Λ) {f : Site → ↥Λ} (hf : ∀ z ∈ S, (f z).val = z)
    (hH : 0 ≤ H) (h₁ : 1 ≤ Q * ((R:ℝ)^ρ * U)^m) (hg : twoPoint ν (b.val-a.val) ≤ H)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ R → SeparatedCharge ν a.val b.val S m l
      (Q * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m * H)) :
    (clock f).power (law G a b) S m ≤
      C * (L:ℝ)^((3-(ρ+3*θ))*m) * Q * H *
        (((S.card:ℝ)/R^3)^θ * ((R:ℝ)^3*U))^m := by
  have hb := (zero_le_one.trans h₁)
  have hh := mul_nonneg hb hH
  have he := marked (R := R) (ρ := ρ) hν hm a b hf hh
    (hg.trans (le_mul_of_one_le_left hH h₁)) (fun l hl hl' => by
      rw [mul_right_comm _ H]
      exact hd l hl hl')
  exact (sparse_law s hm.pos hh he ht ht' hR hS).trans_eq
    (price_change (Nat.cast_pos.mpr hR) (Nat.cast_nonneg _) _ _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
