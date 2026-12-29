module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Dilation

/-! Move the weak limit to the reference sphere. Its exterior
projection is also measurable on the inside. The cube estimate is
proved on the original lattice before passing to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open StatisticalMechanics

local notation "rad" => Thermal.Bond.width

def back (sc : Scales Q Δ) (s : Spacing) (w : Magnetic Q) : Magnetic Q :=
  restrict exterior (action sc (reciprocalScale s) w)

theorem back_pair (sc : Scales Q Δ) (s : Spacing) (w : Magnetic Q)
    (hv : AEStronglyMeasurable[info exterior] v Q.toMeasure) :
    ⟪back sc s w,v⟫_ℝ = ⟪w,action sc s v⟫_ℝ := by
  rw [back,Dual.left hv,← (action sc (reciprocalScale s)).inner_map_map w (action sc s v),
    undo sc s v]

theorem back_norm (sc : Scales Q Δ) (s : Spacing) (w : Magnetic Q) :
    ‖back sc s w‖ ≤ ‖w‖ :=
  (norm_condExpL2_le (𝕜 := ℝ) (info_le exterior)
    (action sc (reciprocalScale s) w)).trans_eq
      ((action sc (reciprocalScale s)).norm_map w)

theorem cylinder_probe {U : Set (Point 2)} (hF : Cylinder U F) (Q : FieldLaw 2) :
    AEStronglyMeasurable[info U] (probe Q F) Q.toMeasure :=
  hF.measurable.aestronglyMeasurable.congr
    (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F).symm

theorem Origin.box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hw : Origin ν hS f h.pos p s w)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : s.val ≤ 1)
    {U : Set (Point 2)} (hF : Cylinder U F) :
    |⟪w,probe Q F⟫_ℝ| ≤ K * (s.val/8)^(-ρ) * ‖restrict (Dual.cube s) (probe Q F)‖ := by
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  have hl := Dual.box_limit hν hS (vanishing_reciprocal h.strict h.pos)
    h.limit.1 (cluster_competes hν hS hf h.cluster).1
    (Separation.Transfer.rectangular 0 (half_pos hp)) hF
  refine le_of_tendsto_of_tendsto (hw F).abs
    ((hl.mono_left hk).const_mul (K * (s.val/8)^(-ρ))) ?_
  have hq := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    h.strict.tendsto_atTop).const_mul_atTop hp
  filter_upwards [hm,(hq.eventually_ge_atTop 8).filter_mono hk] with i hi hj
  have hg : 2 ≤ rad (s.val/8) (u i) := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    ((by norm_num : (2:ℝ)*4 = 8).trans_le hj)
  let a := reciprocal (u i) (h.pos i)
  let A := location a ⁻¹' Dual.cube s
  let Z := Thermal.Bond.read ν hS f a F
  have he : ⟪innerWall ν s (u i),Z⟫_ℝ =
      ⟪innerWall ν s (u i),Dual.boxPrediction A Z⟫_ℝ := by
    rw [innerWall,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm,real_inner_comm (Dual.boxPrediction A Z)]
    exact congrArg (_ * ·) (inner_condExpL2_eq_inner_fun (Cell.information_le A) Z _
      (Dual.wall_box ν (h.pos i) hg)).symm
  rw [he]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right
    (innerWall_bound hν hi (one_le_two.trans hg) ht) (norm_nonneg _))

theorem Origin.inside (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p s w) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : s.val ≤ 1) :
    AEStronglyMeasurable[info interior] (back sc s w) Q.toMeasure := by
  let B := K * (s.val/8)^(-ρ)
  refine Dual.shared (s := unit) (B := B) hν hS hf h sc
    (restrict_measurable _ _) le_rfl fun y hy => ?_
  let E := {z : Magnetic Q | |⟪back sc s w,z⟫_ℝ| ≤ B * ‖restrict (Dual.cube unit) z‖}
  have hc : Continuous (fun z : Magnetic Q => restrict (Dual.cube unit) z) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le (Dual.cube unit))).continuous
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id).abs
    (continuous_const.mul hc.norm)
  suffices y ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY,hh⟩ := Wall.approximate hy hε
  refine ⟨probe Q Y,?_,hh⟩
  change |⟪back sc s w,probe Q Y⟫_ℝ| ≤ _
  rw [back_pair sc s w (cylinder_probe hY Q),action_probe]
  have hp : 0 < s.val := s.property
  exact (hw.box hν hS hf h hk hm ht (resized_cylinder hY Δ s).1).trans
    (mul_le_mul_of_nonneg_left (cube_contract sc s Y) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
