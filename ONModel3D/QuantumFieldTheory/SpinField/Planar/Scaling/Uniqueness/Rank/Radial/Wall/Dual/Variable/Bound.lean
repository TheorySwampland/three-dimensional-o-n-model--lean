module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import Mathlib.Tactic.FieldSimp

/-! Local observables with moving support can be tested through a fixed
inner prediction box once the mesh dominates the support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Thermal.Bond (width radius_sample box_subset_ball)
open Barrier.Compact (StrongOn from_strong)
open Barrier.Compact.Variable (Active source)
open History.Moment (DX)
open StatisticalMechanics

variable {r : ℕ → ℕ} {X : ℕ → Bond.Observable} {ρ K M a B : ℝ} {n m : ℕ}
    {p : Ultrafilter ℕ} {v : Magnetic Q}

theorem wall_box (ν : Thermal.Bond.State) {G : Bond.Observable} (hn : 0 < n) (ha : 2 ≤ width a n)
    (hg : DependsOn G (box m : Set Site)) (hm : 2*(m:ℝ) < width a n) :
    AEStronglyMeasurable[Cell.information
      (location (reciprocal n hn) ⁻¹' Metric.ball (0 : Point 2) (a/2))]
        (predicted ν (width a n) G) ν.toMeasure := by
  obtain ⟨F,hF⟩ := Stiffness.Decouple.exists_observe hg
  have hl := Stiffness.Window.dependsOn_resample betaChi (box_subset_ball hm) F
  rw [hF] at hl
  let W : Bond.Observable := ⟨_,continuous_resample betaChi (Thermal.Bond.ball (width a n)) G⟩
  refine AEStronglyMeasurable.congr (f := W)
    (Cell.measurable_local W.continuous.measurable ?_).aestronglyMeasurable
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν.toMeasure _).symm
  intro σ τ he
  apply hl
  intro x hx
  apply he
  rw [Set.mem_preimage,Metric.mem_ball,dist_zero_right]
  refine (Collision.norm_le_radius _).trans_lt ?_
  change radius (fun j => (reciprocal n hn).val * (x j:ℝ)) < _
  rw [radius_sample,div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  have hh := (Barrier.norm_wall
    (show x ∈ Barrier.wall (Thermal.Bond.ball (width a n)) from hx)).2
  unfold width at ha hh
  linarith only [ha,hh]

theorem through (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    {G : Bond.Observable} (hn : 0 < n) (ha : 2 ≤ width a n) (ha' : a ≤ 1)
    (hg : DependsOn G (box m : Set Site)) (hm : 2*(m:ℝ) < width a n)
    (hd : 0 < DX ν G (width 1 n)) (hY : Outside (1/4) Y) :
    |⟪source ν n G,read ν hS f (reciprocal n hn) Y⟫_ℝ| ≤
      DX ν G (width a n) / DX ν G (width 1 n) *
        ‖boxPrediction (location (reciprocal n hn) ⁻¹' Metric.ball (0 : Point 2) (a/2))
          (read ν hS f (reciprocal n hn) Y)‖ := by
  let A := location (reciprocal n hn) ⁻¹' Metric.ball (0 : Point 2) (a/2)
  let Z := read ν hS f (reciprocal n hn) Y
  have ho : Outside (a/4) Y :=
    fun ω η he => hY ω η fun g hg => he g fun x hx => hg x (hx.trans
      (div_le_div_of_nonneg_right ha' (by norm_num)))
  have hp : ⟪predicted ν (width 1 n) G,Z⟫_ℝ = ⟪predicted ν (width a n) G,Z⟫_ℝ :=
    (Barrier.orthogonal hν hS f hn hY G).trans (Barrier.orthogonal hν hS f hn ho G).symm
  have he : ⟪predicted ν (width a n) G,Z⟫_ℝ =
      ⟪predicted ν (width a n) G,boxPrediction A Z⟫_ℝ := by
    rw [real_inner_comm,real_inner_comm (boxPrediction A Z)]
    exact (inner_condExpL2_eq_inner_fun (Cell.information_le A) Z _
      (wall_box ν hn ha hg hm)).symm
  change |⟪source ν n G,Z⟫_ℝ| ≤ _
  rw [source,real_inner_smul_left,hp,he,abs_mul,abs_of_pos (inv_pos.mpr hd),
    div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ (boxPrediction A Z))
    (inv_pos.mpr hd).le

theorem room (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i) (ht : Tendsto r (p : Filter ℕ) atTop)
    (ha : 0 < a) : ∀ᶠ i in p, 0 < r i ∧ 2*(r i:ℝ) < width a (u i) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (8/a)
  have h₁ := (div_lt_iff₀' ha).mp hL
  filter_upwards [ht.eventually_gt_atTop 0,hm L] with i hi hj
  refine ⟨hi,?_⟩
  have h₂ : (L:ℝ) * r i ≤ u i := by exact_mod_cast hj
  unfold width
  linarith only [mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_lt_mul_of_pos_right h₁ (Nat.cast_pos.mpr hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable
end
