module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization

/-! Read the normalized heat direction against an arbitrary exterior
cylinder through a much smaller concentric box. No choice of an inner
magnetic realization of the heat bond is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open StatisticalMechanics
open Thermal.Bond (D P width direction wall_depends wall norm_P D_pos radius_sample)
open Barrier.Compact (StrongOn from_strong)

variable {a B : ℝ} {n : ℕ}

theorem wall_box (ν : Thermal.Bond.State) (hn : 0 < n) (ha : 2 ≤ width a n) :
    AEStronglyMeasurable[Cell.information
      (location (reciprocal n hn) ⁻¹' Metric.ball (0 : Point 2) (a/2))]
        (P ν (width a n) 0) ν.toMeasure := by
  have hm := wall_depends ν (by linarith only [ha] : 1 < width a n) 0
  rw [Thermal.Bond.move_zero] at hm
  refine AEStronglyMeasurable.congr (f := wall ν (width a n) 0)
    (Cell.measurable_local (wall ν (width a n) 0).continuous.measurable ?_).aestronglyMeasurable
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν.toMeasure _).symm
  intro σ τ he
  apply hm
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
    (hn : 0 < n) (ha : 2 ≤ width a n) (ha' : a ≤ 1) (hY : Outside (1/4) Y) :
    |⟪direction ν (width 1 n) 0,read ν hS f (reciprocal n hn) Y⟫_ℝ| ≤
      D ν (width a n) / D ν (width 1 n) *
        ‖boxPrediction (location (reciprocal n hn) ⁻¹' Metric.ball (0 : Point 2) (a/2))
          (read ν hS f (reciprocal n hn) Y)‖ := by
  let A := location (reciprocal n hn) ⁻¹' Metric.ball (0 : Point 2) (a/2)
  let Z := read ν hS f (reciprocal n hn) Y
  have ho : Outside (a/4) Y :=
    fun ω η he => hY ω η fun g hg => he g fun x hx => hg x (hx.trans
      (div_le_div_of_nonneg_right ha' (by norm_num)))
  have hp : ⟪P ν (width 1 n) 0,Z⟫_ℝ = ⟪P ν (width a n) 0,Z⟫_ℝ := by
    rw [← predicted_heat,← predicted_heat]
    exact (Barrier.orthogonal hν hS f hn hY _).trans
      (Barrier.orthogonal hν hS f hn ho _).symm
  have he : ⟪P ν (width a n) 0,Z⟫_ℝ = ⟪P ν (width a n) 0,boxPrediction A Z⟫_ℝ := by
    rw [real_inner_comm,real_inner_comm (boxPrediction A Z)]
    exact (inner_condExpL2_eq_inner_fun (Cell.information_le A) Z _
      (wall_box ν hn ha)).symm
  change |⟪direction ν (width 1 n) 0,Z⟫_ℝ| ≤ _
  rw [direction,real_inner_smul_left,hp,he,abs_mul,abs_of_pos (inv_pos.mpr (D_pos hν _)),
    div_eq_inv_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (D_pos hν _)).le
  exact (abs_real_inner_le_norm _ (boxPrediction A Z)).trans_eq (by rw [norm_P hν])

variable {l : Filter ℕ} {v : Magnetic Q}

theorem limit [l.NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hk : l ≤ atTop)
    (hv : StrongOn hS f h.pos l (fun i => direction ν (width 1 (u i)) 0) v)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hb : ∀ᶠ i in l, D ν (width a (u i)) / D ν (width 1 (u i)) ≤ B)
    (hY : Cylinder U Y) (ho : Outside (1/4) Y) :
    |⟪v,probe Q Y⟫_ℝ| ≤ B * ‖restrict (Metric.ball (0 : Point 2) (a/2)) (probe Q Y)‖ := by
  have ht := h.strict.tendsto_atTop
  have hm := box_limit hν hS (vanishing_reciprocal h.strict h.pos)
    h.limit.1 (cluster_competes hν hS hf h.cluster).1
    (Separation.Transfer.rectangular 0 (half_pos ha)) hY
  have hy := from_strong hk (Thermal.Bond.strong_read hS f h.pos ν Q Y)
  refine le_of_tendsto_of_tendsto (hv.inner h.limit.1 hk hy).abs
    ((hm.mono_left hk).const_mul B) ?_
  have hq := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht).const_mul_atTop ha
  filter_upwards [hb,(hq.eventually_ge_atTop 8).filter_mono hk] with i hi hj
  have hg : 2 ≤ width a (u i) := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    ((by norm_num : (2:ℝ)*4 = 8).trans_le hj)
  exact (through hν hS f (h.pos i) hg ha' ho).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end
