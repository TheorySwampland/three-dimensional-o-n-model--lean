module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Effect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Array
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the price of a packet and identify its limit after averaging the angular panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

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

variable {v : ℝ → Point 2} {c : Panel → Fin 3 → Fin 3 → ℝ} {B : ℝ}

theorem View.packet_calm (S : View hν F p s T W κ M δ R₀ Λ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ ∀ v c, Guided v c B → ∀ μ : Mark, ∀ a, 0 < a → a ≤ r →
      ∀ e, 0 < e → e ≤ r → ∀ q ∈ panel, Calm hν F p Q Δ A (packet Δ W v c (seed Δ W a μ) e q) := by
  obtain ⟨A,r,hA,hr,h⟩ := pair_calm_view S
  refine ⟨3*(3*(B*A)),r,by positivity,hr,fun v c hv μ a ha ha' e he he' q hq => ?_⟩
  exact Calm.contraction (fun i j => h e a he he' ha ha' (.inr (i,j)) μ q.2 (v q.1) hq.2 (hv.near _ hq.1))
    hA (hv.bounded q hq)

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

variable {R d B : ℝ} {z : Config 2 n} {x : Point 2} {v : ℝ → Point 2}
    {c : Panel → Fin 3 → Fin 3 → ℝ}

theorem View.stage_mean (S : View hν F p s T W κ M δ R₀ Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (hv : Guided v c B) (η : Fin n → Mark) (μ : Mark) (i j : Fin 3) :
    ContinuousOn (fun q => mean Λ Δ W (tagPair μ η i j) (stage x z d v q)) panel :=
  fun q hq => (S.continuousAt _ (h.free_stage hd hd' hv q hq)).comp_continuousWithinAt
    ((stage_continuous x z d hv.path).continuousOn q hq)

theorem View.view_limit (S : View hν F p s T W κ M δ R₀ Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (hv : Guided v c B) (η : Fin n → Mark) (μ : Mark) :
    let a (r : ℝ × ℝ) (q : Panel) := view Λ Δ W η z x d r.1
      (stretch Δ d (packet Δ W v c (seed Δ W r.1 μ) r.2 q))
    (∀ᶠ r in nested, IntegrableOn (a r) panel) ∧
    Tendsto (fun r => ∫ q in panel, a r q) nested
      (𝓝 (d^(markEnergy Δ μ) * effect Λ Δ W η z x d v c μ)) := by
  intro a
  let b (r : ℝ × ℝ) (i j : Fin 3) (q : Panel) :=
    Λ (array Δ W (stamp n d r) (tagPair μ η i j) (stage x z d v q))
  let b₀ (i j : Fin 3) (q : Panel) := mean Λ Δ W (tagPair μ η i j) (stage x z d v q)
  have hall (i j : Fin 3) := S.array_integral (tagPair μ η i j)
    (stage_continuous x z d hv.path).continuousOn (h.free_stage hd hd' hv) (hv.continuous i j)
  have hi : ∀ᶠ r in nested, ∀ i j, IntegrableOn (fun q => c q i j * b r i j q) panel :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (stamp_fine n hd).eventually (hall i j).1
  have hi₀ (i j : Fin 3) : IntegrableOn (fun q => c q i j * b₀ i j q) panel :=
    ((hv.continuous i j).mul (S.stage_mean h hd hd' hv η μ i j)).integrableOn_compact panel_compact

  have hp : ∀ᶠ r : ℝ × ℝ in nested, 0 < r.1 ∧ 0 < r.2 :=
    (nested_fst.eventually self_mem_nhdsWithin).and (nested_snd.eventually self_mem_nhdsWithin)
  have he : ∀ᶠ r in nested, a r = fun q => d^(markEnergy Δ μ)*d^3 * panelWork c (b r) q := by
    filter_upwards [hp] with r hr
    exact funext fun q => view_packet η z x v c hd hr.1 hr.2 μ q
  constructor
  · filter_upwards [hi,he] with r hr h'
    rw [h']
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hr i j).const_mul _
  have ht : Tendsto (fun r => ∑ i, ∑ j, ∫ q in panel, c q i j * b r i j q) nested
      (𝓝 (∑ i, ∑ j, ∫ q in panel, c q i j * b₀ i j q)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hall i j).2.comp (stamp_fine n hd)
  change Tendsto _ nested (𝓝 (d^(markEnergy Δ μ) * (d^3 * ∫ q in panel, panelWork c b₀ q)))
  rw [← mul_assoc,panelWork_integral hi₀]
  refine (ht.const_mul _).congr' ?_
  filter_upwards [hi,he] with r hr h'
  rw [h',integral_const_mul,panelWork_integral hr]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
