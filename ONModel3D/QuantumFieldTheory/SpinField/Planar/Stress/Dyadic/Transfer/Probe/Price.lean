module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Cost

/-! The price of a two-report test depends quadratically on the
ambient dimension, even when its derivative is evaluated on a
smaller table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Mesh.Chain.Variation Posterior
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

def motionWeight (a B : ℝ) :=
  (1 + momentCost a B 2) * Real.sqrt (Real.sqrt (Cluster.scaleCost a B))

variable {a B m : ℝ}

theorem motionWeight_pos (ha : 0 < a) (hB : 1 ≤ B) : 0 < motionWeight a B := by
  have hx := momentCost_pos ha hB 2
  have hy := Cluster.scaleCost_pos ha hB
  unfold motionWeight
  positivity

private theorem sqrt_eighth {x y : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt (x * y ^ 8)) = Real.sqrt (Real.sqrt x) * y ^ 2 := by
  have he : y ^ 8 = ((y ^ 2) ^ 2) ^ 2 := by ring
  rw [he, Real.sqrt_mul hx, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq (sq_nonneg _)]

theorem motionRowPrice_le (I : Type) [Fintype I] {L : ℝ}
    (ha : 0 < a) (hB : 1 ≤ B) (hm : |m| ≤ momentCost a B 2) :
    motionRowPrice I L a B m ≤
      motionWeight a B * Grid.dimension I ^ 2 * Real.exp (-(L ^ 2) / 4) := by
  unfold motionRowPrice productPrice motionWeight
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    sqrt_eighth (Cluster.scaleCost_pos ha hB).le]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) (by positivity))
    (Real.exp_pos _).le).trans_eq ?_
  ring

theorem motionRowPrice_nonneg (I : Type) [Fintype I] (L a B m : ℝ) :
    0 ≤ motionRowPrice I L a B m :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {S : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {h D : ℝ} {L : ℕ}

/-- The row estimate with the mark-independent price. -/
theorem Bounds.motion_rows_le {H : WindowData S.pos S.signal S.velocity}
    {U : Acceleration H} (ht : Bounds ν h a B T) (he : Trim T S e D)
    (ha : 0 < a) (hB : 1 ≤ B) (hl : 64 ≤ (L : ℝ))
    (hr : 32 ≤ a * (L : ℝ)) (hb : B ≤ (L : ℝ))
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ (L : ℝ)) (hs : MotionAt (L : ℝ))
    (h₀ : Central U ν L)
    (hS : ∀ i, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ))) (S.signal i))
    (hd : ∀ i b j, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ)))
      (H.drive i (probe b) j))
    (hu : ∀ i b c j, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ)))
      (U.change i b c j)) (hm' : |m| ≤ momentCost a B 2) :
    (∀ j b c, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (U.ordered ν (output S.signal (Trim.restrict e p))).totalPair j b c *
        (product T p - m))
        (motionWeight a B * Grid.dimension (I ⊕ Fin 2) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4))) ∧
    (∀ j k, j ≠ k → ∀ b c d, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (U.ordered ν (output S.signal (Trim.restrict e p))).totalTriple j k b c d *
        (product T p - m))
        (motionWeight a B * Grid.dimension (I ⊕ Fin 2) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4))) := by
  obtain ⟨hp, ht'⟩ := ht.motion_rows he ha hB hl hr hb hm hs h₀ hS hd hu m
  exact ⟨fun j b c => (hp j b c).mono (motionRowPrice_le _ ha hB hm'),
    fun j k hjk b c d => (ht' j k hjk b c d).mono (motionRowPrice_le _ ha hB hm')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
