module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Reaction
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! A common compact set for insertions and strong convergence of their integrated states. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

/-- The states of a uniformly bounded family in the frame are precompact. -/
theorem compact_calm_view (S : View hν F p s T W κ M δ R₀ Λ) {A : ℝ} (hA : 0 ≤ A) :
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

end

section
open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

theorem strong_integral_view (S : View hν F p s T W κ M δ R₀ Λ) {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] {A : ℝ} (hA : 0 ≤ A) {Z : ℝ → Θ → Table} {x : space Q Δ}
    (hc : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ q ∂μ, Calm hν F p Q Δ A (Z e q))
    (hi : ∀ᶠ e : ℝ in 𝓝[>] 0, Integrable (fun q => Table.state (normalizedKernel Q) Δ (Z e q)) μ)
    (hw : ∀ w : Word, ∃ b : Θ → ℝ, (∀ᵐ q ∂μ, Tendsto (fun e => ⟪Table.state (normalizedKernel Q) Δ (Z e q),
      vector (magneticExtension (normalizedKernel Q)) Δ w⟫) (𝓝[>] 0) (𝓝 (b q))) ∧
      (∫ q, b q ∂μ) = ⟪x,vector (magneticExtension (normalizedKernel Q)) Δ w⟫) :
    Tendsto (fun e => ∫ q, Table.state (normalizedKernel Q) Δ (Z e q) ∂μ) (𝓝[>] 0) (𝓝 x) := by
  let a (e : ℝ) (q : Θ) := Table.state (normalizedKernel Q) Δ (Z e q)
  obtain ⟨L,hL,hcv,hz,hmem⟩ := compact_calm_view S hA
  obtain ⟨H,hH,hint⟩ := compact_integral (μ := μ) hL hcv hz
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ q ∂μ, a e q ∈ L := hc.mono fun _ h => h.mono fun _ hc' => hmem _ hc'
  refine compact_word_limit hH ?_ fun w => ?_
  · filter_upwards [hp,hi] with e he hei using hint (a e) he hei
  let v := vector (magneticExtension (normalizedKernel Q)) Δ w
  obtain ⟨b,hb,hb'⟩ := hw w
  have hl : Tendsto (fun e => ∫ q, ⟪a e q,v⟫ ∂μ) (𝓝[>] 0) (𝓝 (∫ q, b q ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*‖v‖) ?_ ?_ (integrable_const _) hb
    · filter_upwards [hi] with e he using he.1.inner aestronglyMeasurable_const
    · filter_upwards [hp] with e he
      exact he.mono fun q hq => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hB _ hq) (norm_nonneg _))
  rw [hb'] at hl
  refine hl.congr' ?_
  filter_upwards [hi] with e he
  change (∫ q, ⟪a e q,v⟫ ∂μ) = ⟪∫ q, a e q ∂μ,v⟫
  simp_rw [real_inner_comm v]
  exact integral_inner he _

end

section
open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {v : ℝ → Point 2} {c : Panel → Fin 3 → Fin 3 → ℝ} {A B : ℝ} {Y D : Table}

theorem Reproduces.strong_view (h : Reproduces Q Δ W v c Y D) (S : View hν F p s T W κ M δ R₀ Λ)
    (hg : Guided v c B) (hY : Y ∈ Clean (ball 0 small)) (hA : 0 ≤ A)
    (hc : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ q ∈ panel, Calm hν F p Q Δ A (packet Δ W v c Y e q)) :
    Tendsto (fun e => ∫ q in panel, Table.state (normalizedKernel Q) Δ (packet Δ W v c Y e q))
      (𝓝[>] 0) (𝓝 (Table.state (normalizedKernel Q) Δ D)) := by
  refine strong_integral_view S hA (hc.mono fun _ he => panel_ae.mono he) (hg.state_integrable S.templates hY) ?_
  intro w
  obtain ⟨a,ha,he⟩ := h w
  refine ⟨panelWork c a,panel_ae.mono fun q hq => ?_,he⟩
  simp only [packet,map_sum,sum_inner,map_smul,real_inner_smul_left]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (ha i j q hq).const_mul _

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
