module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Price
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! An integration over unit time and the shell. It covers a straight
displacement of the mark and a stationary mark acted on by a field
which vanishes at its centre. -/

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

abbrev Panel := ℝ × Point 2

def panel : Set Panel := Set.Icc (0:ℝ) 1 ×ˢ shell

theorem panel_compact : IsCompact panel := isCompact_Icc.prod shell_compact

theorem panel_ae : ∀ᵐ q ∂(volume.restrict panel), q ∈ panel := ae_restrict_mem panel_compact.measurableSet

instance panel_finite : IsFiniteMeasure (volume.restrict panel) :=
  isFiniteMeasure_restrict.mpr panel_compact.measure_lt_top.ne

theorem panel_integral {f : Panel → ℝ} (hf : ContinuousOn f panel) :
    (∫ q in panel, f q) = ∫ r in Set.Icc (0:ℝ) 1, ∫ y in shell, f (r,y) := by
  have hi := hf.integrableOn_compact (μ := volume) panel_compact
  unfold IntegrableOn panel at hi
  unfold panel
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi ⊢
  exact integral_prod _ hi

/-- A controlled path in the frame and the weights on the shell. -/
structure Guided (v : ℝ → Point 2) (c : Panel → Fin 3 → Fin 3 → ℝ) (B : ℝ) : Prop where
  path : Continuous v
  near : ∀ r ∈ Set.Icc (0:ℝ) 1, dist (v r) base ≤ reach
  continuous : ∀ i j, ContinuousOn (fun q => c q i j) panel
  bounded : ∀ q ∈ panel, ∀ i j, |c q i j| ≤ B

variable {v : ℝ → Point 2} {c : Panel → Fin 3 → Fin 3 → ℝ} {B : ℝ}

/-- The stress in the shell acting beside a small table. -/
def packet (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (v : ℝ → Point 2)
    (c : Panel → Fin 3 → Fin 3 → ℝ) (Y : Table) (e : ℝ) (q : Panel) : Table :=
  ∑ i, ∑ j, c q i j • (place q.2 (scaled Δ e (W i j)) * place (v q.1) Y)

/-- Its action on scalar readings of the pair of tables. -/
def panelWork (c : Panel → Fin 3 → Fin 3 → ℝ) (a : Fin 3 → Fin 3 → Panel → ℝ) (q : Panel) : ℝ :=
  ∑ i, ∑ j, c q i j * a i j q

theorem Guided.weigh_continuous (h : Guided v c B) {a : Fin 3 → Fin 3 → Panel → ℝ}
    (ha : ∀ i j, ContinuousOn (a i j) panel) : ContinuousOn (panelWork c a) panel :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (h.continuous i j).mul (ha i j)

theorem Guided.state_continuous (h : Guided v c B) (hW : Templates hν F p s T W κ M δ)
    {Y : Table} (hY : Y ∈ Clean (ball 0 small)) {e : ℝ} (he : 0 < e) (he' : 2*e < small) :
    ContinuousOn (fun q => Table.state (normalizedKernel Q) Δ (packet Δ W v c Y e q)) panel := by
  simp only [packet,map_sum,map_smul]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (h.continuous i j).smul ?_
  exact (state_pair_continuous s (scaled_ball hW i j he he') hY).comp (f := fun q : Panel => (q.2,v q.1))
    (continuous_snd.prodMk (h.path.comp continuous_fst)).continuousOn
    (fun q hq => ⟨hq.2,mem_closedBall.mpr (h.near _ hq.1)⟩)

/-- One common bound for all contractions with bounded coefficients. -/
theorem Scene.packet_calm (S : Scene hν s T W κ M δ m X U K Λ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ ∀ v c, Guided v c B → ∀ μ : Mark, ∀ a, 0 < a → a ≤ r →
      ∀ e, 0 < e → e ≤ r → ∀ q ∈ panel, Calm hν F p Q Δ A (packet Δ W v c (seed Δ W a μ) e q) := by
  obtain ⟨A,r,hA,hr,h⟩ := pair_calm S
  refine ⟨3*(3*(B*A)),r,by positivity,hr,fun v c hv μ a ha ha' e he he' q hq => ?_⟩
  exact Calm.contraction (fun i j => h e a he he' ha ha' (.inr (i,j)) μ q.2 (v q.1) hq.2 (hv.near _ hq.1))
    hA (hv.bounded q hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
