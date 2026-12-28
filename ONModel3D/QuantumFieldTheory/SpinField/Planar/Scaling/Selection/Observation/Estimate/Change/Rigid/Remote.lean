module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Patch

/-! # Choose the separating label simultaneously for all axes of a discarded tuple -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

open Mesh.Chain

variable {V : Jet} {H : Potential} {C K F : ℝ}

open scoped Classical

omit [Fintype I] in
private theorem off_factor
    (hv : ∀ j, T.pos j ∉ u → V (T.pos j) = 0)
    (hh : ∀ j k, T.pos j ∉ u → T.pos k ∉ u → H (T.pos j) (T.pos k) = 0)
    (i : Fin n → I) (ho : ∀ l, T.pos (i l) ∉ u) (d : Fin n → Axis) :
    Report.factor T V (edgeFlux H) h i d = 0 := by
  have he (j k l : Fin n) : edgeFlux H (T.pos (i j)) (T.pos (i k)) (T.pos (i l)) =
      rigidFlux 0 (T.pos (i j)) (T.pos (i k)) (T.pos (i l)) := by
    simp [edgeFlux, hh _ _ (ho k) (ho l), hh _ _ (ho j) (ho l), hh _ _ (ho j) (ho k),
      rigidFlux, Chain.velocity]
  have hz := (Response.Flux.coefficient_congr (x := T.pos ∘ i) (J := V) (K := fun _ => 0)
    (fun j => hv _ (ho j)) he d).trans (Chain.coefficient_rigid _ _ _ _)
  rw [Report.factor, hz, mul_zero]

theorem Design.long_tuple (ht : Design T ν b u η h a B m D R w E G)
    (hC : 0 ≤ C) (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (hv : ∀ j, T.pos j ∉ u → V (T.pos j) = 0)
    (hh : ∀ j k, T.pos j ∉ u → T.pos k ∉ u → H (T.pos j) (T.pos k) = 0)
    (hn : n ≤ 3) (hn' : 0 < n) (i : Fin n → I) :
    ∃ k : Fin n, (Function.Injective i ∧ ¬Chain.close T w n i) →
      ∀ d, |Report.factor T V (edgeFlux H) h i d| *
        Report.farCost ν T h a B m ρ i d k ≤ unitPrice h a B m ρ D R C E := by
  by_cases hi : Function.Injective i ∧ ¬Chain.close T w n i
  · by_cases hj : ∃ j, T.pos (i j) ∈ u
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨δ, hδ, k, hk⟩ := Support.split_exists hn ht.width hi.2 j
      have hm : Support.Split (normal T h) w i j k δ := hk
      refine ⟨k, fun _ d => ?_⟩
      have hd := (hm.distance ν ht.inside.normal (mul_pos (Support.shell_positive hδ) ht.width)
        (ht.room _ hδ) (fun j => (ht.bounds.signal j).measurable)
        (fun j d c => (ht.bounds.velocity j d c).measurable) d).trans (ht.outer _ hj _ hδ)
      exact mul_le_mul (weight_bound hl hC ht.radius ht.spacing ht.small ht.positions hn i d)
        (far_le ht.rate ht.envelope m ρ ht.dimension hd)
        (by unfold Report.farCost Report.price; positivity)
        (by have := ht.radius; have := ht.spacing; positivity)
    · push Not at hj
      refine ⟨⟨0,hn'⟩, fun _ d => ?_⟩
      rw [off_factor hv hh i hj d, abs_zero, zero_mul]
      exact ht.unit_nonneg hC
  · exact ⟨⟨0,hn'⟩, fun h => (hi h).elim⟩

theorem Design.omitted (ht : Design T ν b u η h a B m D R w E G)
    (hC : 0 ≤ C) (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (hv : ∀ j, T.pos j ∉ u → V (T.pos j) = 0)
    (hh : ∀ j k, T.pos j ∉ u → T.pos k ∉ u → H (T.pos j) (T.pos k) = 0)
    (hn : n ≤ 3) (hn' : 0 < n) :
    ∃ j : (Fin n → I) → Fin n,
      Report.omittedCost ν T V (edgeFlux H) h a B m w ρ j ≤
        D ^ 3 * (216 * unitPrice h a B m ρ D R C E) := by
  choose j hj using ht.long_tuple hC hl hv hh hn hn'
  refine ⟨j, ?_⟩
  unfold Report.omittedCost Report.remote
  convert Response.Price.weighted_sum (P := fun i => Function.Injective i ∧ ¬Chain.close T w n i)
    (f := fun i d => |Report.factor T V (edgeFlux H) h i d| *
      Report.farCost ν T h a B m ρ i d (j i)) hn ht.dimension (ht.unit_nonneg hC) hj using 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Function.Injective i ∧ ¬Chain.close T w n i
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi]

theorem Design.farPrice (ht : Design T ν b u η h a B m D R w E G)
    (hC : 0 ≤ C) (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (hv : ∀ j, T.pos j ∉ u → V (T.pos j) = 0)
    (hh : ∀ j k, T.pos j ∉ u → T.pos k ∉ u → H (T.pos j) (T.pos k) = 0) :
    ∃ j k, Report.farPrice ν T V H h a B m w ρ j k ≤ sumPrice h a B m ρ D R C E := by
  obtain ⟨j, hj⟩ := ht.omitted hC hl hv hh (by decide : 2 ≤ 3) (by decide)
  obtain ⟨k, hk⟩ := ht.omitted hC hl hv hh (le_refl 3) (by decide)
  exact ⟨j, k, (add_le_add hj hk).trans_eq (two_mul _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
