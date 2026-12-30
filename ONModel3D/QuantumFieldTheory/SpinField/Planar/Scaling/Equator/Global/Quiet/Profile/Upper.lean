module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The response of a sensor of small support in any positive field that
is bounded on the ball of radius eight. The field outside that ball may
have any strength, and only the mass of the sensor enters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.LeeYang StatisticalMechanics.Stiffness
open Stress.Fixed Stress.Fixed.Gap Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Collision (Window UnitFn)
open Sphere
open Sphere.Probe (mean)
open Sphere.Probe.Box (weights weights_nonneg axial axial_eq axial_limit)
open Critical (mem_box_norm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {B L m : ℝ} {N : ℕ} {a f : RealTest} {Ω : Finset Site}

private theorem spin_mean (o i : ↥Ω) (a : Site → ℝ) :
    LeeYang.mean (Current.Twist.action Ω fun j : ↥Ω => a j.val) (fun σ => (σ i).val 0) =
      Screen.Dose.m (Twist.graphWeight (first o) (last o) (XY.freeCoupling betaChi Ω Ω)) a i := by
  have hi (G : (↥Ω → Circle) → ℝ) :=
    (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding G
  have hw (η : Pattern 2 Ω) : Real.exp (Current.Twist.action Ω (fun j : ↥Ω => a j.val) η) =
      Screen.Dose.weight (induced betaChi o Ω) a (XY.points ↥Ω η) := by
    rw [Current.Twist.weight_action]
    change _ = induced betaChi o Ω (XY.points ↥Ω η) * Pressure.field a (XY.points ↥Ω η)
    rw [induced_weight betaChi o (Finset.Subset.refl Ω)]
    refine congrArg₂ (· * ·) rfl (congrArg Real.exp ?_)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (a i.val * ·) (FixedCenter.Large.Plane.re_point (η i)).symm
  change LeeYang.mean _ _ = Twist.average (Screen.Dose.weight (induced betaChi o Ω) a) _
  rw [Twist.average,← hi,← hi,LeeYang.mean,LeeYang.partition]
  simp only [hw,FixedCenter.Large.Plane.re_points]

/-- The bound is uniform in the field outside the ball of radius eight. -/
theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hB : 0 ≤ B) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (z : UnitFn) {a f : RealTest} {m : ℝ},
      Report.scale z N ≤ L / Report.unit ν N → Window a → Window f →
      (∀ x, ‖x‖ ≤ 8 → a x ≤ B) → (∀ x, 1 < ‖x‖ → f x = 0) → Mass z N f m →
      mean (law ν S z (mesh N)) a f ≤ C * (Report.unit ν N / (N:ℝ)^3) * m := by
  obtain ⟨C,hC,h⟩ := Screen.Dose.local_bound hν Current.bounded_twist (mul_nonneg hB hL.le)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hN hp
  intro z a f m hz ha hf hab hi hm
  refine le_of_tendsto (axial_limit hν hS z (mesh N) ha hf) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with Ω h₀
  let o : ↥Ω := ⟨0,h₀ (Finset.mem_singleton_self _)⟩
  let H (x : Site) : ℝ := (mesh N).val^3 * (z (mesh N)).val *
    a (OrderedPhase.samplePoint (inverseMesh (mesh N)) x)
  have hu := Report.unit_pos hν hp
  have hs := Report.scale_pos z N
  have hH : 0 ≤ H := fun x => mul_nonneg hs.le (ha.2 _)
  have hn := weights_nonneg z (mesh N) Ω hf
  have hx (y : Site) (hy : y ∈ move 0 (box (8*N))) : H y ≤ B * L / Report.unit ν N := by
    have hy' : y ∈ box (8*N) := by
      rw [← zero_add y] at hy
      exact (mem_move 0 y).mp hy
    have he : ‖OrderedPhase.samplePoint (inverseMesh (mesh N)) y‖ ≤ 8 := by
      rw [show ‖OrderedPhase.samplePoint (inverseMesh (mesh N)) y‖ = (mesh N).val * ‖y‖ by
        rw [samplePoint_inverseMesh]
        exact norm_sample_site (mesh N) y,mesh_val hp,← div_eq_inv_mul,
        div_le_iff₀ (Nat.cast_pos.mpr hp)]
      exact (mem_box_norm.mp hy').trans_eq (by push_cast; rfl)
    calc
      H y ≤ Report.scale z N * B := mul_le_mul_of_nonneg_left (hab _ he) hs.le
      _ ≤ L / Report.unit ν N * B := mul_le_mul_of_nonneg_right hz hB
      _ = _ := by ring
  have hb := (hN 0 Ω o (XY.freeCoupling betaChi Ω Ω)
    (XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le _ _) le_rfl H hH hx).1
  rw [axial_eq]
  calc
    _ ≤ ∑ i, weights z (mesh N) Ω f i * (C * Report.unit ν N / (N:ℝ)^3) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hm : i.val ∈ box N
      · refine mul_le_mul_of_nonneg_left ?_ (hn i)
        refine (spin_mean o i H).trans_le (hb i ?_)
        rw [← zero_add i.val]
        exact (mem_move 0 i.val).mpr (Critical.Cut.box_subset (by omega) hm)
      · rw [support z hp hi i hm,zero_mul,zero_mul]
    _ = C * (Report.unit ν N / (N:ℝ)^3) * ∑ i, weights z (mesh N) Ω f i := by
      rw [← Finset.sum_mul,mul_comm,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm Ω) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
