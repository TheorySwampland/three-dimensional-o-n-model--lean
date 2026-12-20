module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Record

/-! Translation of a periodic section to the common row and the support
of the two conditional readings, os/vector/bridge.md, lines 21–34 and 52–61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram LayerChain Separation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge (Disc)
open Activation (pr continuous_pr)

variable {T : Type} [AddCommGroup T] {N : ℕ+} {i j : Fin N}

theorem integral_readSection [Fintype T] (hij : i ≠ j) (β : ℝ) (p : Site →+ T)
    (k : Fin 3) (L w : ℕ) (a : ℤ) (P : AngleLaw i j (slab k L 0 w))
    (F : C(Pattern N (face k L), ℝ)) :
    (∫ σ, readSection hij p k L w a P F (project i j σ) ∂(torusLaw N β p).toMeasure) =
      ∫ z, F z ∂(rowLaw (face k L) (P.update hij (torusState N β p))).toMeasure := by
  let G := fun σ => P.readout hij (face_slab k L w) F (pr i j σ)
  have hc : Continuous G :=
    (P.continuous_readout hij (face_slab k L w) F).comp (continuous_pr i j)
  have ht := (translationInvariant_iff _).mp (stationary_torusState N β p) (Pi.single k a)
  calc
    _ = ∫ σ, G (shift (Pi.single k a) σ) ∂(torusState N β p).toMeasure :=
      (integral_periodLaw p (torusLaw N β p) (hc.comp (continuous_shift (Pi.single k a)))).symm
    _ = ∫ σ, G σ ∂(torusState N β p).toMeasure := by
      rw [← integral_translate _ _ hc, ht]
    _ = _ := P.integral_readout hij (face_slab k L w) (torusState N β p) F

variable [DecidableEq T] {p : Site →+ T} {k : Fin 3} {L w : ℕ}

theorem free_congr (hij : i ≠ j) (β : ℝ) (a : ℤ) (F : C(Pattern N (face k L), ℝ))
    {U V : T → Disc i j} (he : ∀ x ∈ region p k L a (w+1), U x = V x) :
    readSection hij p k L (w+1) a (freeAngles i j β _) F U =
      readSection hij p k L (w+1) a (freeAngles i j β _) F V :=
  free_readout_congr hij (face_slab k L (w+1)) β F (localRecord_congr a he)

theorem wired_congr (hij : i ≠ j) (β : ℝ) (a : ℤ) (F : C(Pattern N (face k L), ℝ))
    {U V : T → Disc i j} (he : ∀ x ∈ region p k L a (w+1), U x = V x) :
    readSection hij p k L w a (wiredAngles hij β _) F U =
      readSection hij p k L w a (wiredAngles hij β _) F V :=
  wired_readout_congr hij (face_slab k L w) β F
    (fun x hx => localRecord_congr a he x (neighborhood_slab k L 0 w hx))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
