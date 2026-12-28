module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Price

/-! A small table is sampled by restricting the reports of the full
marked table. Its ordered derivatives are tested against the original
magnetic pair, including the two private noises. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Posterior
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

open Variation

def Weighted {K J : Type} [Fintype K] [Fintype J]
    (ν : Grid.Law) (T : Grid.Table (K ⊕ Fin 2)) (U : Grid.Table J) (e : J ↪ K ⊕ Fin 2)
    (m E : ℝ) : Prop :=
  ∃ V : ∀ p, Ordered (observedTable U ν (Trim.restrict e p)),
    (∀ j a b, MeanAbs (joint ν (K ⊕ Fin 2)).toMeasure
      (fun p => (V p).totalPair j a b * (product T p - m)) E) ∧
    (∀ j k, j ≠ k → ∀ a b c, MeanAbs (joint ν (K ⊕ Fin 2)).toMeasure
      (fun p => (V p).totalTriple j k a b c * (product T p - m)) E)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {S : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {h a B D E F m : ℝ} {L : ℕ}

theorem Weighted.mono (hw : Weighted ν T S e m E) (hle : E ≤ F) :
    Weighted ν T S e m F := by
  obtain ⟨V, hp, ht⟩ := hw
  exact ⟨V, fun j b c => (hp j b c).mono hle,
    fun j k hjk b c d => (ht j k hjk b c d).mono hle⟩

theorem Weighted.of_motion_rows {H : WindowData S.pos S.signal S.velocity}
    (U : Acceleration H)
    (hp : ∀ j a b, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (U.ordered ν (output S.signal (Trim.restrict e p))).totalPair j a b *
        (product T p - m)) E)
    (ht : ∀ j k, j ≠ k → ∀ a b c, MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (U.ordered ν (output S.signal (Trim.restrict e p))).totalTriple j k a b c *
        (product T p - m)) E) :
    Weighted ν T S e m E :=
  ⟨fun p => U.ordered ν (output S.signal (Trim.restrict e p)), hp, ht⟩

theorem Bounds.weighted {H : WindowData S.pos S.signal S.velocity}
    {U : Acceleration H} (ht : Bounds ν h a B T) {i : I ⊕ Fin 2}
    (he : Trim {T with root := i} S e D)
    (ha : 0 < a) (hB : 1 ≤ B) (hl : 64 ≤ (L : ℝ))
    (hr : 32 ≤ a * (L : ℝ)) (hb : B ≤ (L : ℝ))
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ (L : ℝ)) (hs : MotionAt (L : ℝ))
    (h₀ : Central U ν L)
    (hS : ∀ i, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ))) (S.signal i))
    (hd : ∀ i b j, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ)))
      (H.drive i (probe b) j))
    (hu : ∀ i b c j, Controlled ν (Real.exp (-13 * (L : ℝ))) (Real.exp (13 * (L : ℝ)))
      (U.change i b c j)) (m : ℝ) :
    Weighted ν T S e m (motionRowPrice (I ⊕ Fin 2) L a B m) := by
  obtain ⟨hp, ht'⟩ := (ht.reroot i).motion_rows he ha hB hl hr hb hm hs h₀ hS hd hu m
  exact Weighted.of_motion_rows U hp ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
