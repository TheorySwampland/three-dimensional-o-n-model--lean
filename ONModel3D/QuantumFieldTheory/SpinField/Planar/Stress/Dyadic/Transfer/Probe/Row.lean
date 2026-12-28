module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Accurate

/-! The global square estimate for a marked table can use a much
weaker signal bound than the central-ball estimate. Here the rates
decay exponentially in the report scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Mesh.Chain.Variation Posterior
open Posterior.Cluster (Square)
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

/-- Price condition for the extended velocity and acceleration probes. -/
def MotionAt (L : ℝ) : Prop :=
  Acceleration.orderedPrice (Real.exp (-13 * L)) (Real.exp (13 * L)) *
    (1 + L) ^ 10 ≤ Real.exp (L ^ 2)

theorem eventually_motionAt : ∀ᶠ L : ℝ in atTop, MotionAt L := by
  obtain ⟨C, hC⟩ := Acceleration.ExpBound.price 1 1
  have ht : Tendsto (fun L : ℝ => 13 / 4 * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually hC, eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (C * (13 / 4) + 10)] with L h h₀ h₁
  have hu := h (Real.exp (13 / 4 * L)) ⟨Real.one_le_exp_iff.mpr (by positivity), le_rfl⟩
  have he : Real.exp (13 / 4 * L) ^ 4 = Real.exp (13 * L) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he, one_mul, one_div, ← Real.exp_neg, ← neg_mul] at hu
  have hy : 1 + L ≤ Real.exp L := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul ((le_abs_self _).trans hu)
    (pow_le_pow_left₀ (by positivity) hy 10) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h₁ h₀]

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {S : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {h a B D : ℝ} {L : ℕ}

theorem MotionAt.card (hs : MotionAt (L : ℝ))
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ (L : ℝ)) :
    Acceleration.orderedPrice (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ))) *
      Grid.dimension J ^ 10 ≤ Real.exp ((L : ℝ) ^ 2) := by
  have hy : Grid.dimension J ≤ 1 + (L : ℝ) := add_le_add le_rfl hm
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Grid.dimension_pos J).le hy 10)
    (Acceleration.orderedPrice_pos (Real.exp_pos _)
      (Real.one_le_exp_iff.mpr (by positivity))).le).trans hs

def motionRowPrice (I : Type) [Fintype I] (L a B m : ℝ) :=
  Real.exp (-(L ^ 2) / 4) * Real.sqrt (Real.sqrt (productPrice a B m I))

private theorem sqrt_price (L P : ℝ) :
    Real.sqrt (Real.exp (-(L ^ 2))) *
      Real.sqrt (Real.sqrt (Real.exp (L ^ 2)) * Real.sqrt P) =
    Real.exp (-(L ^ 2) / 4) * Real.sqrt (Real.sqrt P) := by
  rw [Real.sqrt_mul (Real.sqrt_nonneg _), ← mul_assoc, ← Real.exp_half,
    ← Real.exp_half, ← Real.exp_half, ← Real.exp_add]
  ring_nf

/-- A row may use only a subset of the reports. Both marked reports
are kept in the ambient expectation measured under the true law. -/
theorem Bounds.weighted_row (ht : Bounds ν h a B T) (he : Trim T S e D)
    (ha : 0 < a) (hB : 1 ≤ B) (hl : 64 ≤ (L : ℝ))
    (hr : 32 ≤ a * (L : ℝ)) (hb : B ≤ (L : ℝ))
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ (L : ℝ))
    (f : (J × Fin 2 → ℝ) → ℝ) (m : ℝ)
    (hf : Square (joint ν J).toMeasure
      (fun p => f (output S.signal p)) (Real.exp ((L : ℝ) ^ 2)))
    (hc : ∀ y, (∑ i, (y i) ^ 2) ≤ (L : ℝ) ^ 4 → |f y| ≤ Real.exp (-((L : ℝ) ^ 6))) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => f (output S.signal (Trim.restrict e p)) * (product T p - m))
      (motionRowPrice (I ⊕ Fin 2) L a B m) := by
  have hd := Report.mean_abs hl hm ha hr (zero_le_one.trans hB) hb
    (ht.trim he).signal hf (fun p => hc (output S.signal p))
  have hp := Trim.preserving_restrict ν e
  have hu := hf.comap hp
  have hi := (memLp_two_iff_integrable_sq hu.measurable.aestronglyMeasurable).mpr hu.integrable
  refine ⟨hi.integrable_mul (ht.product_two ha hB m), ?_⟩
  unfold motionRowPrice
  rw [← sqrt_price]
  refine weighted_abs hu (ht.product_square ha hB m) ?_
  have hk := integral_map hp.aemeasurable
    (f := fun p => |f (output S.signal p)|) hf.measurable.abs.aestronglyMeasurable
  rw [hp.map_eq] at hk
  exact hk.symm.trans_le hd.bound

/-- Weighted ordered derivatives of the retained table, evaluated with
the two marked observations from the full table. -/
theorem Bounds.motion_rows {H : WindowData S.pos S.signal S.velocity}
    {U : Acceleration H} (ht : Bounds ν h a B T) (he : Trim T S e D)
    (ha : 0 < a) (hB : 1 ≤ B) (hl : 64 ≤ (L : ℝ))
    (hr : 32 ≤ a * (L : ℝ)) (hb : B ≤ (L : ℝ))
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ (L : ℝ)) (hs : MotionAt (L : ℝ))
    (h₀ : Central U ν L)
    (hS : ∀ i, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ))) (S.signal i))
    (hd : ∀ i b j, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ)))
      (H.drive i (probe b) j))
    (hu : ∀ i b c j, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ)))
      (U.change i b c j)) (m : ℝ) :
    (∀ j b c, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (U.ordered ν (output S.signal (Trim.restrict e p))).totalPair j b c *
        (product T p - m)) (motionRowPrice (I ⊕ Fin 2) L a B m)) ∧
    (∀ j k, j ≠ k → ∀ b c d, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (U.ordered ν (output S.signal (Trim.restrict e p))).totalTriple j k b c d *
        (product T p - m)) (motionRowPrice (I ⊕ Fin 2) L a B m)) := by
  have hc := Real.exp_pos (-13 * (L : ℝ))
  have hp : 1 ≤ Real.exp (13 * (L : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  constructor
  · intro j b c
    exact ht.weighted_row he ha hB hl hr hb hm (fun y => (U.ordered ν y).totalPair j b c) m
      ((U.totalPair_square hc hp hS hd hu j b c).mono (hs.card hm))
      (fun y hy => (h₀ y hy).1 j b c)
  intro j k hjk b c d
  exact ht.weighted_row he ha hB hl hr hb hm (fun y => (U.ordered ν y).totalTriple j k b c d) m
    ((U.totalTriple_square hc hp hS hd hu j k b c d).mono (hs.card hm))
    (fun y hy => (h₀ y hy).2 j k hjk b c d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
