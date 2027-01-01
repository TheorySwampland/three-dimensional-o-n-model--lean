module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Off
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Physical
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A slowly decreasing inner radius gives genuine separated observations and the same price at every later stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

theorem slow (hu : (u : Filter ℕ) ≤ atTop) {P : ℕ → ℝ → Prop}
    (hp : ∀ s > 0, ∀ᶠ i in u, P i s) :
    ∃ c : ℕ → ℝ, Tendsto c u (𝓝 0) ∧ (∀ i, 0 < c i) ∧ ∀ᶠ i in u, P i (c i) := by
  classical
  let r := fun n : ℕ => (1:ℝ)/(n+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let n (i : ℕ) := Nat.findGreatest (fun j => P i (r j)) i
  have ht : Tendsto n u atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [(eventually_ge_atTop k).filter_mono hu,hp _ (hr k)] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  exact ⟨r ∘ n,tendsto_one_div_add_atTop_nhds_zero_nat.comp ht,fun _ => hr _,
    (hp _ (hr 0)).mono fun i hi => show (fun j => P i (r j)) (n i) from
      Nat.findGreatest_spec (P := fun j => P i (r j)) (Nat.zero_le i) hi⟩

def major (D : Point 2 → ℝ) (p : Point 2) := |D p| * ‖p‖^(-(13/4:ℝ))

theorem test_cost (d : ℝ) (L D : Point 2 → ℝ) (c : ℕ → ℝ)
    {B : ℝ} (hB : ∀ q, |intensity d L q| ≤ B) (i : ℕ) (p : Point 2) :
    |test (delta d L D 0) c i p| ≤ B*|d| *|D p| := by
  refine (test_le ..).trans ?_
  rw [window,abs_mul,abs_of_nonneg (cut_mem _ _).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (cut_mem _ _).2).trans ?_
  rw [delta_zero,abs_mul,abs_mul,abs_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

theorem test_support {i : ℕ} {p : Point 2} {r : ℝ}
    (hr : ∀ y, D y ≠ 0 → ‖y‖ ≤ r) (hc : 0 < c i)
    (hp : test (delta d L D 0) c i p ≠ 0) : ‖p‖ ∈ Icc (c i) r := by
  constructor
  · exact le_of_not_gt fun h => hp (by simp [test,window,trim,cut_one hc h.le])
  exact hr p fun h => hp (by simp [test,window,trim,delta_zero,h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
