module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Record

/-! Identify translated graph averages with the free and wired section
readings, os/vector/bridge.md, lines 21–34 and 52–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram LayerChain
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Separation (rowTest freeAngles wiredAngles)

theorem shell_move (k : Fin 3) (L : ℕ) (a : ℤ) (w : ℕ) :
    shell k L a w = move (Pi.single k a) (shell k L 0 w) := by
  rw [shell, slab_move k L a (w+1), slab_move k L a w, shell]
  exact (Finset.map_sdiff _ _).symm

variable {T : Type} [AddCommGroup T] {N : ℕ+} {i j : Fin N}

theorem length_localRecord (p : Site →+ T) (k : Fin 3) (a : ℤ) (U : T → Charge.Disc i j)
    (x : Site) :
    Amplitude.length (localRecord p k a U) x = slide (p (Pi.single k a)) (radii U) (p x) := by
  simp only [Amplitude.length, localRecord, map_add, slide, radii]

variable [Fintype T] [DecidableEq T] {p : Site →+ T} {k : Fin 3} {L w : ℕ}

theorem read_free (hij : i ≠ j) (β : ℝ)
    (hp : Set.InjOn p (neighborhood (slab k L 0 (w+1)) : Set Site)) (a : ℤ)
    (F : C(Pattern N (face k L), ℝ)) (U : T → Charge.Disc i j) :
    Twist.average (weight β p (radii U) k L w a) (observeAngle hij p k L a F U) =
      readSection hij p k L (w+1) a (freeAngles i j β _) F U := by
  let g := face_slab k L (w+1)
  let H := rowTest hij g F (localRecord p k a U)
  rw [weight, slab_move k L a, observeAngle_slide hij p a F U g]
  refine (average_slide p (Pi.single k a) (slab k L 0 (w+1)) β (radii U)
    (fun z => H (fun x => z (p x.val)))).trans ?_
  exact induced_average hp i j β _ (localRecord p k a U)
    (fun x _ => length_localRecord p k a U x) H

theorem read_wired (hij : i ≠ j) (β : ℝ)
    (hp : Set.InjOn p (neighborhood (slab k L 0 (w+1)) : Set Site)) (a : ℤ)
    (F : C(Pattern N (face k L), ℝ)) (U : T → Charge.Disc i j) :
    (∫ b : Circle, Twist.conditional ((shell k L a w).image p)
        (weight β p (radii U) k L w a) (observeAngle hij p k L a F U) (fun _ => b) ∂XY.uniform) =
      readSection hij p k L w a (wiredAngles hij β _) F U := by
  let g := face_slab k L w
  let H := rowTest hij g F (localRecord p k a U)
  rw [weight, slab_move k L a, shell_move k L a, observeAngle_slide hij p a F U g]
  refine Eq.trans ?_ (induced_conditional_average hp (neighborhood_slab k L 0 w) hij β
    (slide (p (Pi.single k a)) (radii U)) (localRecord p k a U)
    (fun x _ => length_localRecord p k a U x) H)
  exact integral_congr_ae (ae_of_all _ fun b =>
    conditional_slide p (Pi.single k a) (slab k L 0 (w+1)) β (radii U)
      (fun z => H (fun x => z (p x.val))) (shell k L 0 w) b)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
