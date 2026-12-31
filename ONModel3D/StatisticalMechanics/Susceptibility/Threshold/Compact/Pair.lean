module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reached

/-! The moving reading has one fixed normalization on every smaller
shell. For each radius first test its weak limit against an exterior
magnetic word. Only then send the inner radius to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable Magnetic)
open Bond.Single.Barrier.Compact (from_strong weak)
open Uniqueness Uniqueness.Rank.Radial.Wall
open Read.Word.Variable hiding reached wall_bound
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Shear.Net.Window (Atom radial)
open Infrared.Correlation (tick tick_unit)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ M Δ : ℝ}
    {s : Spacing} {sc : Scales Q Δ} {x : Read.space Q Δ}

theorem Input.wall_bound (ha : Input ν p u r X ρ M) (hs : s.val ≤ 1) :
    ∀ᶠ i in p, ‖innerWall ν s (u i) (X i)‖ ≤ M*(s.val/8)^(-ρ) := by
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  filter_upwards [ha.norm_pos,ha.relative _ hp (by linarith only [hs])] with i hi hj
  exact (innerWall_norm _ hi).trans_le hj

theorem Input.origin (ha : Input ν p u r X ρ M) (hS : IsRawField S)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop) (hs : s.val ≤ 1) :
    ∃ w : Magnetic Q, ‖w‖ ≤ M*(s.val/8)^(-ρ) ∧ Origin ν hS f h.pos p s X w :=
  weak hS h.limit.1 hk
    (mul_nonneg ha.positive.le (Real.rpow_nonneg (div_nonneg s.property.le (by norm_num)) _))
    (ha.wall_bound hs)

theorem test (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (ha : Input ν p u r X ρ M) (hs : s.val ≤ 1)
    (hx : Reader ν hS f h.pos p sc s X x) (a : Atom) :
    Tendsto (fun i => response ν (u i) (X i) (Read.observation ν hS f Q Δ s a (h.pos i)))
      (p : Filter ℕ) (𝓝 ⟪x,radial (normalizedKernel Q) Δ a.val⟫_ℝ) := by
  obtain ⟨w,hw,hx',_⟩ := hx
  have hi := (Read.reflected_value hp a Δ).measurable (Dual.remote_out (Read.block_inside Q a) Δ)
  rw [← hx' hp a,Read.back_pair sc s w hi]
  exact (Read.weak_strong hw (from_strong hk (Read.polynomial hν hS hf h sc hp s a))
    (ha.wall_bound hs)).congr fun i =>
      (response_pair hν (Read.observation_far ν hS f Q Δ s a (h.pos i))).symm

theorem measures (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (ha : Input ν p u r X ρ M) (hs : s.val ≤ 1)
    (hx : Reader ν hS f h.pos p sc s X x) (A : Read.Test) :
    Tendsto (fun i => Read.Word.Variable.measure ν hS f Q Δ s (h.pos i) (X i) A)
      (p : Filter ℕ) (𝓝 ⟪x,Read.vectorize Q Δ A⟫_ℝ) := by
  simp only [Read.Word.Variable.measure,Read.vectorize,Finsupp.linearCombination_apply,Finsupp.sum,
    inner_sum,real_inner_smul_right,smul_eq_mul]
  exact tendsto_finsetSum _ fun a _ => (test hν hS hf h hk hp ha hs hx a).const_mul _

open Read (clock vectorize) in
theorem reached (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (ha : Input ν p u r X ρ M)
    {sc : Scales Q (dimension f Q)} {d : ℝ}
    {x : Read.space Q (dimension f Q)} {Z : ℕ → Read.space Q (dimension f Q)}
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) X (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 x)) :
    Reached ν hS f Q h.pos X p d x := by
  intro A
  let y := vectorize Q (dimension f Q) A
  have hl := hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hl _ (half_pos hε)] with j hj
  have hj' := (measures hν hS hf h hk hp ha (tick_unit j).2 (hZ j) A).const_mul ((tick j)^d)
  rw [← real_inner_smul_left] at hj'
  filter_upwards [Metric.tendsto_nhds.mp hj' _ (half_pos hε)] with i hi
  exact (dist_triangle _ ⟪(tick j)^d • Z j,y⟫_ℝ _).trans_lt
    ((add_lt_add hi hj).trans_eq (add_halves ε))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
