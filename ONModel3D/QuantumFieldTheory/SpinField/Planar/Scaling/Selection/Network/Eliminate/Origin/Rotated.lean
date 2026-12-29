module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Tactic.FinCases

/-! Turn each moving wall into the fixed zero plane on the original
coupling. A fixed signed coordinate change follows a moving translation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Rotated

open Critical Filter MeasureTheory NonGaussian Recovery QFTInfra.Foundation
open StatisticalMechanics (shift)
open StatisticalMechanics.Stiffness.Markov (reindex reindex_symm)
open Recovery.Letter.Restart.Symmetry (Signed Space site point point_linear point_linear_apply embed_site)
open Strong.Mesh (field)
open Letter.Packet.Field.Annulus (move)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2

private abbrev frame : Space := ⟨Equiv.swap 0 2, fun i => decide (i = 0)⟩

private theorem site_frame : site frame = (Outside.turn 0).symm := by
  have he : (site frame).symm = Outside.turn 0 := by
    ext x i
    change frame.pull Neg.neg x i = Outside.turn 0 x i
    fin_cases i <;> simp [Signed.pull, Signed.twist, Equiv.swap_apply_def, Outside.turn_apply]
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm he

private theorem reindex_turn (h : ℕ) (σ : Ω) :
    reindex (Outside.turn h).symm σ =
      reindex (site frame) (shift (Pi.single 2 (h : ℤ)) σ) := by
  rw [site_frame]
  funext y
  change σ ((Outside.turn h).symm y) = σ (Pi.single 2 (h : ℤ) + (Outside.turn 0).symm y)
  apply congrArg σ
  funext i
  fin_cases i <;> simp [Outside.turn_symm_apply, sub_eq_add_neg]

private theorem inverse_turn_preserving {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) (h : ℕ) :
    MeasurePreserving (reindex (N := 2) (Outside.turn h).symm) ν.toMeasure ν.toMeasure := by
  let e := Outside.turn h
  have hf := Outside.turn_preserving hν h
  have hg := (reindex (N := 2) e.symm).continuous.measurable
  refine ⟨hg, ?_⟩
  calc
    _ = (ν.toMeasure.map (reindex e)).map (reindex e.symm) :=
      congrArg (fun m : Measure Ω => m.map (reindex e.symm)) hf.map_eq.symm
    _ = ν.toMeasure := by
      rw [Measure.map_map hg hf.measurable, show (reindex e.symm : Ω → Ω) ∘ reindex e = id from
        funext (reindex_symm e), Measure.map_id]

private theorem mesh_rotate {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) (g : Space) (σ : Ω) :
    field S z a (reindex (site g) σ) = Meet.Restart.Tagged.Omit.rotate g (field S z a σ) := by
  have ht := ((lattice_scaled hS z) a).2
  symm
  apply ContinuousLinearMap.ext
  intro f
  let k := Meet.Restart.Tagged.Omit.spatial g f
  have hh := (site g).hasSum_iff.mpr (ht σ k)
  refine (hh.congr_fun ?_).unique (ht (reindex (site g) σ) f)
  intro y
  have hy : point_linear g (location a y) = location a (site g y) := by
    change point_linear g (a.val • embed y) = a.val • embed (site g y)
    rw [map_smul, embed_site, point_linear_apply]
  have hk : k (location a (site g y)) = f (location a y) := by
    rw [← hy]
    change f ((point_linear g).symm (point_linear g (location a y))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  change (a.val ^ 3 * (z a).val) * ⟪f (location a y), (σ (site g y)).val⟫_ℝ =
    (a.val ^ 3 * (z a).val) * ⟪k (location a (site g y)), (σ (site g y)).val⟫_ℝ
  rw [hk]

private theorem rotate_preserving {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) :
    MeasurePreserving (Meet.Restart.Tagged.Omit.rotate frame) μ.toMeasure μ.toMeasure := by
  have := OrderedPhase.fieldLaw_t2Space 2
  let R := Meet.Restart.Tagged.Omit.rotate frame
  have hc : Continuous R := ((Meet.Restart.Tagged.Omit.spatial frame).precomp ℝ).continuous
  have hm : MeasurePreserving (reindex (N := 2) (site frame)) ν.toMeasure ν.toMeasure := by
    rw [site_frame]
    exact inverse_turn_preserving hν 0
  have fixed (d : Spacing) : (law ν S z d).map R = law ν S z d := by
    let F := field S z d
    have hF : Measurable F := (lattice_scaled hS z d).1
    have he : R ∘ F = F ∘ reindex (site frame) :=
      funext fun σ => (mesh_rotate hS z d frame σ).symm
    change (ν.map F).map R = ν.map F
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hc.measurable hF, he, ← Measure.map_map hF hm.measurable, hm.map_eq]
  have ht := ((ProbabilityMeasure.continuous_map hc).tendsto μ).comp hl
  have hμ : μ.map R = μ :=
    tendsto_nhds_unique_of_eventuallyEq ht hl (.of_forall fun n => fixed (a n))
  exact ⟨hc.measurable, congrArg ProbabilityMeasure.toMeasure hμ⟩

theorem realization {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing} {h : ℕ → ℕ} {c : ℝ}
    (q : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (ht : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 c)) :
    ∃ τ : Field 2 → Field 2, MeasurePreserving τ μ.toMeasure μ.toMeasure ∧
      Recovery.Plane.Realization ρ ν.toMeasure μ
        (fun i => reindex (Outside.turn (h i)).symm ∘ π i) (τ ∘ G)
        (fun i => field S z (a i)) := by
  let b (i : ℕ) : Site := Pi.single 2 (h i : ℤ)
  let v : Point 2 := Pi.single 2 c
  have hv : Tendsto (fun i => location (a i) (b i)) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j = 2
    · subst j
      simpa only [location, b, v, Pi.single_eq_same, Int.cast_natCast] using ht
    · simp [location, b, v, hj]
  have qs := Recovery.Plane.Embedding.shifted q hν hS ha hl hv
  let τ := Meet.Restart.Tagged.Omit.rotate frame ∘ move v
  have hp : MeasurePreserving τ μ.toMeasure μ.toMeasure :=
    (rotate_preserving hν hS hl).comp (Recovery.Plane.stationary hν hS ha hl v)
  refine ⟨τ, hp, fun i => (inverse_turn_preserving hν (h i)).comp (q.mesh i),
    hp.comp q.field, q.measurable, fun f => ?_⟩
  simp only [Function.comp_apply, reindex_turn, mesh_rotate hS]
  exact qs.limit (Meet.Restart.Tagged.Omit.spatial frame f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Rotated
