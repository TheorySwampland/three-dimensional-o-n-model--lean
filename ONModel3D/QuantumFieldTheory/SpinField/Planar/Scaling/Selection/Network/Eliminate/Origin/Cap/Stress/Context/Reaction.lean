module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Strong
import Mathlib.Tactic.Linarith

/-! Convergence of the shell integral in the radial space from the
identities obtained by testing on one word at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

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
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {v : ℝ → Point 2} {c : Panel → Fin 3 → Fin 3 → ℝ} {A B : ℝ} {Y D : Table}

/-- Shell integration against exterior words reproduces the given table. -/
def Reproduces (Q : FieldLaw 2) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (v : ℝ → Point 2)
    (c : Panel → Fin 3 → Fin 3 → ℝ) (Y D : Table) : Prop :=
  ∀ w, ∃ a : Fin 3 → Fin 3 → Panel → ℝ,
    (∀ i j, ∀ q ∈ panel, Tendsto (fun e => ⟪Table.state (normalizedKernel Q) Δ
      (place q.2 (scaled Δ e (W i j)) * place (v q.1) Y),
        vector (magneticExtension (normalizedKernel Q)) Δ w⟫) (𝓝[>] 0) (𝓝 (a i j q))) ∧
    (∫ q in panel, panelWork c a q) = ⟪Table.state (normalizedKernel Q) Δ D,
      vector (magneticExtension (normalizedKernel Q)) Δ w⟫

theorem Guided.state_integrable (h : Guided v c B) (hW : Templates hν F p s T W κ M δ)
    (hY : Y ∈ Clean (ball 0 small)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, IntegrableOn (fun q => Table.state (normalizedKernel Q) Δ
      (packet Δ W v c Y e q)) panel := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos small_pos)] with e he
  exact (h.state_continuous hW hY he.1 (by linarith only [he.2])).integrableOn_compact panel_compact

theorem Reproduces.strong (h : Reproduces Q Δ W v c Y D) (S : Scene hν s T W κ M δ m X U K Λ)
    (hg : Guided v c B) (hY : Y ∈ Clean (ball 0 small)) (hA : 0 ≤ A)
    (hc : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ q ∈ panel, Calm hν F p Q Δ A (packet Δ W v c Y e q)) :
    Tendsto (fun e => ∫ q in panel, Table.state (normalizedKernel Q) Δ (packet Δ W v c Y e q))
      (𝓝[>] 0) (𝓝 (Table.state (normalizedKernel Q) Δ D)) := by
  refine strong_integral S hA (hc.mono fun _ he => panel_ae.mono he) (hg.state_integrable S.templates hY) ?_
  intro w
  obtain ⟨a,ha,he⟩ := h w
  refine ⟨panelWork c a,panel_ae.mono fun q hq => ?_,he⟩
  simp only [packet,map_sum,sum_inner,map_smul,real_inner_smul_left]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (ha i j q hq).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
