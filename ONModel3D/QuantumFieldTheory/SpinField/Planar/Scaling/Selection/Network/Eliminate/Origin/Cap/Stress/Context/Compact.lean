module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity

/-! Compactness on the unit frame upgrades convergence against exterior
words to norm convergence. The compact set of available states can be
chosen convex, so the same argument applies after integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial (inner_vector_ext flow)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

/-- The states of a uniformly bounded family in the frame are precompact. -/
theorem compact_calm (S : Scene hν s T W κ M δ m X U K Λ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L : Set (space Q Δ), IsCompact L ∧ Convex ℝ L ∧ 0 ∈ L ∧
      ∀ Z : Table, Calm hν F p Q Δ A Z → Table.state (normalizedKernel Q) Δ Z ∈ L := by
  obtain ⟨C,hC,h⟩ := calm_source hν
  let g := flow (magneticExtension (normalizedKernel Q)) Δ (1/2)
  refine ⟨closure (g '' closedBall 0 (C*A)),
    (s.compact _ ⟨by norm_num,by norm_num⟩).isCompact_closure_image_closedBall _,
    ((convex_closedBall _ _).linear_image g.toLinearMap).closure,
    subset_closure ⟨0,mem_closedBall_self (by positivity),map_zero g⟩,fun Z hZ => ?_⟩
  obtain ⟨h₁,_,h₂⟩ := h S.raw S.probe S.cluster s hA hZ
  exact subset_closure ⟨_,mem_closedBall_zero_iff.mpr h₁,h₂⟩

theorem compact_integral {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Θ} [IsFiniteMeasure μ] {L : Set E} (hL : IsCompact L) (hc : Convex ℝ L)
    (hz : 0 ∈ L) :
    ∃ H : Set E, IsCompact H ∧ ∀ f : Θ → E, (∀ᵐ q ∂μ, f q ∈ L) → Integrable f μ → (∫ q, f q ∂μ) ∈ H := by
  refine ⟨(fun x => μ.real Set.univ • x) '' L,hL.image (continuous_const.smul continuous_id),fun f hf hi => ?_⟩
  rw [← measure_smul_average]
  refine Set.mem_image_of_mem _ ?_
  by_cases h : μ = 0
  · simpa only [h,average_eq,integral_zero_measure,smul_zero] using hz
  have : NeZero μ := ⟨h⟩
  exact hc.average_mem hL.isClosed hf hi

/-- Inside a compact set the exterior words determine the norm topology. -/
theorem compact_word_limit {I : Type*} {l : Filter I} {f : I → space Q Δ} {x : space Q Δ}
    {L : Set (space Q Δ)} (hL : IsCompact L) (hf : ∀ᶠ i in l, f i ∈ L)
    (h : ∀ w, Tendsto (fun i => ⟪f i,vector (magneticExtension (normalizedKernel Q)) Δ w⟫) l
      (𝓝 ⟪x,vector (magneticExtension (normalizedKernel Q)) Δ w⟫)) : Tendsto f l (𝓝 x) := by
  let a (v : space Q Δ) (w : Word) := ⟪v,vector (magneticExtension (normalizedKernel Q)) Δ w⟫
  have hc : Continuous a := continuous_pi fun _ => continuous_id.inner continuous_const
  have ht : Tendsto (fun i => a (f i)) l (𝓝 (a x)) := tendsto_pi_nhds.mpr h
  refine tendsto_nhds.mpr fun V ho hx => ?_
  have hcl := ((hL.diff ho).image hc).isClosed
  have hn : a x ∉ a '' (L \ V) := by
    rintro ⟨v,hv,he⟩
    have he' : v = x := inner_vector_ext fun w => congrFun he w
    exact hv.2 (he'.symm ▸ hx)
  filter_upwards [hf,ht.eventually (hcl.isOpen_compl.mem_nhds hn)] with i hi hi'
  by_contra hnot
  exact hi' ⟨f i,⟨hi,hnot⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
