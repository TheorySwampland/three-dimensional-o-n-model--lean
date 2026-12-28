module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Mark
import Mathlib.Probability.Independence.InfinitePi

/-! Relabel the two independent colors of the marks together with
the internal quarter turn. The two endpoint coordinates in a color
then change sign together, leaving its edge probabilities intact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (sample Mark uniform opening chance kernel_apply restrict)
open Stress.Fixed.Gap.Arm (connected)

private def flip (i : Fin 2 × LatticeBond) : Fin 2 × LatticeBond :=
  (Equiv.swap 0 1 i.1,i.2)

private theorem flip_injective : Function.Injective flip :=
  fun _ _ h => by
    have hi := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    exact Prod.ext ((Equiv.swap 0 1).injective hi) he

private theorem swap_preserving :
    MeasurePreserving (fun w : Mark => fun i => w (flip i)) uniform uniform :=
  ⟨Measurable.of_eval fun i => measurable_pi_apply (flip i),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => volume) flip_injective⟩

private theorem opening_turn (J : LatticeBond → ℝ) (e : LatticeBond) (σ : SpinConfiguration 2) :
    opening J 0 e (turn σ) = opening J 1 e σ := by
  exact congrArg (fun a : ℝ => 1 - Real.exp (-(2 * J e * max a 0)))
    ((congrArg₂ (· * ·) (turn_first σ e.1) (turn_first σ (target e))).trans (neg_mul_neg ..))

private theorem connected_turn (J : LatticeBond → ℝ) (σ : SpinConfiguration 2)
    (w : Mark) (A : Finset Site) :
    connected (restrict A (sample J (turn σ) (fun i => w (flip i)))) 0 =
      connected (restrict A (sample J σ w)) 1 := by
  simp only [connected,restrict,sample,opening_turn,flip,Equiv.swap_apply_left]

theorem chance_turn (J : LatticeBond → ℝ) (t L : ℕ) (σ : SpinConfiguration 2) :
    chance J (three t L 0) (turn σ) = chance J (three t L 1) σ := by
  have he : MeasurableSet (sample J (turn σ) ⁻¹' three t L 0) :=
    Delete.Bond.measurable_sample_at J _ (local_three _ _ _).measurable
  rw [chance,chance,kernel_apply _ _ (local_three _ _ _).measurable,
    kernel_apply _ _ (local_three _ _ _).measurable,← swap_preserving.measure_preimage he.nullMeasurableSet]
  congr 2
  ext w
  simp only [three,Set.mem_preimage,Set.mem_ofPred_eq,ThreeCrossings,connected_turn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
