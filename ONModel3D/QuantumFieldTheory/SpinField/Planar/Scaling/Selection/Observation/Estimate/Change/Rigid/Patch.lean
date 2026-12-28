module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Result

/-! # Sum the posterior variation of retained rows in a marked plan -/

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

def unitPrice (h a B m : ℝ) (ρ : ℕ) (D R C E : ℝ) :=
  (h⁻¹ ^ 3 * (50000 * C * R ^ 3)) * price a B m ρ D E

def sumPrice (h a B m : ℝ) (ρ : ℕ) (D R C E : ℝ) :=
  2 * (D ^ 3 * (216 * unitPrice h a B m ρ D R C E))

theorem Design.unit_nonneg (ht : Design T ν b u η h a B m D R w E G) (hC : 0 ≤ C) :
    0 ≤ unitPrice h a B m ρ D R C E := by
  have hh := ht.spacing
  have hr := ht.radius
  have hp := price_nonneg a B m ρ D E
  unfold unitPrice
  positivity

theorem Design.sum_nonneg (ht : Design T ν b u η h a B m D R w E G) (hC : 0 ≤ C) :
    0 ≤ sumPrice h a B m ρ D R C E := by
  have hu := ht.unit_nonneg hC
  have hd := ht.size
  unfold sumPrice
  positivity

omit [Fintype I] in
theorem weight_bound (hu : Chain.LocalBound V (edgeFlux H) 0 R C 0)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hh : 0 < h) (hs : h ≤ 1)
    (ht : ∀ i, ‖T.pos i‖ ≤ R)
    (hn : n ≤ 3) (i : Fin n → I) (d : Fin n → Posterior.Axis) :
    |Report.factor T V (edgeFlux H) h i d| ≤ h⁻¹ ^ 3 * (50000 * C * R ^ 3) := by
  have he := hu.coefficient hC (zero_le_one.trans hR) n
    (x := T.pos ∘ i) (fun j => by rw [sub_zero]; exact ht _) d
  have hd : Chain.steps d ≤ 3 :=
    (Finset.card_filter_le Finset.univ _).trans (by simpa using hn)
  rw [Report.factor, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh) _)]
  rw [Nat.zero_add] at he
  exact mul_le_mul (pow_le_pow_right₀ ((one_le_inv₀ hh).mpr hs) hd)
    (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hd) (by positivity)))
    (abs_nonneg _) (by positivity)

/-- Each retained patch keeps a larger ball for the posterior comparison.
A flat patch contributes no rows. -/
def Paid (ν : Grid.Law) (b : Spacing) (h E : ℝ) {F : Chain.Flux} :
    Report.Patch T V F w → Prop
  | .flat _ => True
  | .keep labels U e _ =>
    letI := labels
    Trim T U e (100 * w) ∧ localTV T U ν b h w ≤ E

theorem Design.rowCost (ht : Design T ν b u η h a B m D R w E G)
    (hC : 0 ≤ C) (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (j : I) (hc : Trim {T with root := j} U e (100 * w))
    (hp : localTV {T with root := j} U ν b h w ≤ E) (hn : n ≤ 3) :
    Report.rowCost ν {T with root := j} U e V (edgeFlux H) h a B m w ρ n ≤
      D ^ 3 * (216 * unitPrice h a B m ρ D R C E) := by
  have hu : Grid.dimension J ≤ D := (dimension_le e).trans ht.dimension
  have hx (i : J) : ‖U.pos i‖ ≤ R := by rw [hc.pos]; exact ht.positions _
  unfold Report.rowCost Report.near
  refine Response.Price.weighted_sum (P := Grid.Included U w n)
    (f := fun i d => |Report.factor U V (edgeFlux H) h i d| *
      Report.trimCost ν {T with root := j} U e h a B m ρ i d) hn hu (ht.unit_nonneg hC) ?_
  intro i hi d
  have hv := Support.variation ν (ht.inside.reroot j).normal (normal_trim hc h)
    ht.width ht.short (fun j => (ht.bounds.signal j).measurable)
    (fun j t c => (ht.bounds.velocity j t c).measurable) hi d
  exact mul_le_mul (weight_bound hl hC ht.radius ht.spacing ht.small hx hn i d)
    (gap_le ht.rate ht.envelope m ρ ht.dimension hu (hv.trans hp))
    (by unfold Report.trimCost Report.price; positivity)
    (by have := ht.radius; have := ht.spacing; positivity)

theorem Design.localCost (ht : Design T ν b u η h a B m D R w E G)
    (hC : 0 ≤ C) (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (P : Report.Plan T V H w) (hp : ∀ i, Paid ν b h E (P i)) :
    Report.localCost ν P h a B m ρ ≤ D * sumPrice h a B m ρ D R C E := by
  have hrow (i : I) : (P i).cost ν h a B m ρ ≤ sumPrice h a B m ρ D R C E := by
    have hi := hp i
    generalize P i = p at hi ⊢
    cases p with
    | flat hr => exact ht.sum_nonneg hC
    | keep labels U e _ =>
      let _ := labels
      obtain ⟨hc,hu⟩ := hi
      have hz {r : ℕ} := ht.rowCost (n := r) hC hl i hc hu
      exact (add_le_add (hz (by decide : 2 ≤ 3)) (hz (le_refl 3))).trans_eq (two_mul _).symm
  exact (Response.Price.sum_uniform hrow).trans (mul_le_mul_of_nonneg_right
    ((card_le_dimension _).trans ht.dimension) (ht.sum_nonneg hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
