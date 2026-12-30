module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a fixed compact support, joint convergence gives convergence of integrals
even when the indexing filter has no countable basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Planar.Stress.Multiple.Expansion.Window (Block)
open Collision (cell)

theorem compact_limit {I : Type*} {u : Filter I} {L : Set (Config 2 n)} (hL : IsCompact L)
    {f : I → Config 2 n → ℝ} {g : Config 2 n → ℝ}
    (hf : ∀ᶠ i in u, AEStronglyMeasurable (f i) volume ∧ ∀ x ∉ L, f i x = 0)
    (hg : Continuous g) (hz : ∀ x ∉ L, g x = 0)
    (h : ∀ x ∈ L, Tendsto (fun q : I × Config 2 n => f q.1 q.2) (u ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, f i x) u (𝓝 (∫ x, g x)) := by
  have hgc : HasCompactSupport g :=
    hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => Classical.byContradiction fun h' => hx (hz x h')) hL.isClosed)
  have hgi := hg.integrable_of_hasCompactSupport hgc (μ := volume)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (volume.real L + 1)
  have hp : 0 < volume.real L + 1 := by positivity
  have hd : 0 < δ := div_pos hε hp
  have hu : ∀ᶠ q : I × Config 2 n in u ×ˢ 𝓝ˢ L, ‖f q.1 q.2 - g q.2‖ < δ := by
    refine hL.mem_prod_nhdsSet_of_forall fun x hx => ?_
    have hv := ((h x hx).sub ((hg.tendsto x).comp (tendsto_snd (f := u)))).norm
    rw [sub_self,norm_zero] at hv
    exact hv.eventually_lt_const hd
  have hi : Integrable (L.indicator (fun _ => δ)) volume :=
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet
  filter_upwards [hu.curry,hf] with i h₁ h₂
  have hb : ∀ᵐ x ∂volume, ‖f i x - g x‖ ≤ L.indicator (fun _ => δ) x := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx]
      exact (h₁.self_of_nhdsSet x hx).le
    · rw [Set.indicator_of_notMem hx, h₂.2 x hx, hz x hx, sub_zero, norm_zero]
  have hsub : Integrable (fun x => f i x - g x) volume :=
    hi.mono' (h₂.1.sub hgi.aestronglyMeasurable) hb
  have hfi : Integrable (f i) volume := by
    change Integrable (f i - g) volume at hsub
    simpa only [sub_add_cancel] using hsub.add hgi
  rw [dist_eq_norm, ← integral_sub hfi hgi]
  refine (norm_integral_le_of_norm_le hi hb).trans_lt ?_
  rw [integral_indicator_const _ hL.measurableSet, smul_eq_mul]
  exact (mul_lt_mul_of_pos_right (lt_add_one _) hd).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem weight_continuous (b : Block) : Continuous (weight b) :=
  continuous_finsetProd _ fun j _ => (b.f j).continuous.comp (continuous_apply j)

theorem weight_support {b : Block} (hb : b.compact) :
    tsupport (weight b) ⊆ {x | ∀ j, x j ∈ tsupport ⇑(b.f j)} := by
  refine closure_minimal ?_ (isCompact_pi_infinite hb).isClosed
  intro x hx j
  exact subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hx) j (Finset.mem_univ _)))

theorem weight_compact {b : Block} (hb : b.compact) : HasCompactSupport (weight b) :=
  (isCompact_pi_infinite hb).of_isClosed_subset (isClosed_tsupport _) (weight_support hb)

/-- The product of all cells moves each mark by at most one spacing. -/
def corner (a : Spacing) (x : Config 2 n) : Config 2 n :=
  position a ∘ cell a ∘ x

theorem corner_near (a : Spacing) (x : Config 2 n) : dist (corner a x) x ≤ a.val := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg a.property.le).mpr
    (fun j => Current.Lattice.Contact.position_cell a (x j))

theorem corner_limit {I : Type*} {u : Filter I} {a : I → Spacing}
    (ha : Tendsto (fun i => (a i).val) u (𝓝 0)) (x : Config 2 n) :
    Tendsto (fun q : I × Config 2 n => corner (a q.1) q.2) (u ×ˢ 𝓝 x) (𝓝 x) := by
  refine tendsto_snd.congr_dist ?_
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => by rw [dist_comm]; exact corner_near _ _)
    (ha.comp tendsto_fst)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
