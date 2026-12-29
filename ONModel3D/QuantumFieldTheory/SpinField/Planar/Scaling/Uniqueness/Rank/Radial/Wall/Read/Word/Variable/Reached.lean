module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Trace

/-! On each fixed row, the actual smoothed magnetic words converge to
the moving source's radial readings. The highest component is then
read along the same iterated filter as the fixed-bond component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open Planar.Recovery
open Thermal.Bond (Magnetic Observable)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (from_strong)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Shear.Net.Window (Atom radial)
open Thermal.Infrared.Correlation (tick tick_unit)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {s : Spacing} {p : Ultrafilter ℕ}
    {ρ K M Δ : ℝ} {sc : Scales Q Δ} {x : space Q Δ}

theorem response_eq (ν : Thermal.Bond.State) (n : ℕ) (X Y : Observable) :
    response ν n X Y = (DX ν X (Thermal.Bond.width 1 n))⁻¹ *
      ∫ σ, X σ * Y σ ∂ν.toMeasure := by
  rw [response,original,real_inner_smul_left,real_inner_comm,vector,vector,
    ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial]

theorem Reader.test (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1)
    (hx : Reader ν hS f h.pos p sc s X x) (a : Atom) :
    Tendsto (fun i => response ν (u i) (X i) (observation ν hS f Q Δ s a (h.pos i)))
      (p : Filter ℕ) (𝓝 ⟪x,radial (normalizedKernel Q) Δ a.val⟫_ℝ) := by
  obtain ⟨w,hw,hx',_⟩ := hx
  have hi := (reflected_value hp a Δ).measurable (Dual.remote_out (block_inside Q a) Δ)
  rw [← hx' hp a,back_pair sc s w hi]
  exact (weak_strong hw (from_strong hk (polynomial hν hS hf h sc hp s a))
    (wall_bound hK hM ht hm ha hs)).congr fun i =>
      (response_pair hν (observation_far ν hS f Q Δ s a (h.pos i))).symm

def functional (ν : Thermal.Bond.State) (n : ℕ) (X : Observable) : Observable →ₗ[ℝ] ℝ :=
  (innerSL ℝ (original ν n X)).toLinearMap.comp
    (ContinuousMap.toLp 2 ν.toMeasure ℝ).toLinearMap

def measure (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) (X : Observable) : Read.Test →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun a : Atom =>
    response ν n X (observation ν hS f Q Δ s a hn))

theorem sample_measure (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) (X : Observable)
    (A : Read.Test) :
    response ν n X (Read.sample ν hS f Q Δ s hn A) = measure ν hS f Q Δ s hn X A := by
  change functional ν n X (Read.sample ν hS f Q Δ s hn A) = _
  simp only [Read.sample,measure,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  rfl

theorem Reader.measures (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1)
    (hx : Reader ν hS f h.pos p sc s X x) (A : Read.Test) :
    Tendsto (fun i => measure ν hS f Q Δ s (h.pos i) (X i) A)
      (p : Filter ℕ) (𝓝 ⟪x,vectorize Q Δ A⟫_ℝ) := by
  simp only [measure,vectorize,Finsupp.linearCombination_apply,Finsupp.sum,
    inner_sum,real_inner_smul_right,smul_eq_mul]
  exact tendsto_finsetSum _ fun a _ => (hx.test hν hS hf h hk hp hK hM ht hm ha hs a).const_mul _

def form (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (hu : ∀ i, 0 < u i) (X : ℕ → Observable) (j i : ℕ) : Read.Test →ₗ[ℝ] ℝ :=
  measure ν hS f Q (dimension f Q) (clock j) (hu i) (X i)

def reading (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (hu : ∀ i, 0 < u i) (X : ℕ → Observable) (d : ℝ) (A : Read.Test) (a : ℕ × ℕ) : ℝ :=
  (tick a.1)^d * form ν hS f Q hu X a.1 a.2 A

def Reached (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (X : ℕ → Observable) (p : Ultrafilter ℕ) (d : ℝ)
    (x : space Q (dimension f Q)) : Prop :=
  ∀ A : Read.Test, Tendsto (reading ν hS f Q hu X d A) (Word.ladder p)
    (𝓝 ⟪x,vectorize Q (dimension f Q) A⟫_ℝ)

theorem reached (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i))
    {sc : Scales Q (dimension f Q)} {d : ℝ}
    {x : space Q (dimension f Q)} {Z : ℕ → space Q (dimension f Q)}
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) X (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 x)) :
    Reached ν hS f Q h.pos X p d x := by
  intro A
  let y := vectorize Q (dimension f Q) A
  have hl := hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hl _ (half_pos hε)] with j hj
  have hj' := ((hZ j).measures hν hS hf h hk hp hK hM ht hm ha (tick_unit j).2 A).const_mul ((tick j)^d)
  rw [← real_inner_smul_left] at hj'
  filter_upwards [Metric.tendsto_nhds.mp hj' _ (half_pos hε)] with i hi
  exact (dist_triangle _ ⟪(tick j)^d • Z j,y⟫_ℝ _).trans_lt
    ((add_lt_add hi hj).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable
end
