module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Orientation

/-! Separating one moving arm from the remaining five in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {β : ℝ}

variable {a q : Arm} {n d : ℕ} {B : Arm → Block} {u : ℤ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem erase_product (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Arm)
    (B : Arm → Block) (σ : SpinConfiguration 2) :
    word β ν B σ = word β ν (rest a B) σ * value β ν (B a) σ := by
  unfold word rest
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a),
    Finset.prod_subtype (Finset.univ.erase a) (p := fun x => x ∈ Finset.univ.erase a)
      (fun _ => Iff.rfl)]
  rfl

theorem slide_product (hν : Row β ν) (a : Arm)
    (B : Arm → Block) (σ : SpinConfiguration 2) (k : Fin 3) (t : ℕ) :
    word β ν (slide B a k t) σ =
      word β ν (rest a B) σ * value β ν (B a) (moveSpin (Pi.single k (t : ℤ)) σ) := by
  rw [erase_product ν a,slide_same,value_move hν]
  have he : rest a (slide B a k t) = rest a B := by
    funext b
    exact slide_other (Finset.mem_erase.mp b.property).1 B k t
  rw [he]

namespace Split

variable (H : Split n d a q u B)
include H

theorem residual_depends (ν : ProbabilityMeasure (SpinConfiguration 2))
    {Z : Observable} {r : ℕ} (hz : DependsOn Z (box r : Set Site)) (hr : r ≤ n / 4) :
    DependsOn (fun σ => Z σ * word β ν (rest a B) σ) {x | coord q x ≤ u - 2 * d} := by
  have hs : (box r : Set Site) ⊆ {x | coord q x ≤ u - 2 * d} := by
    intro x hx
    have he := (Pressure.box_mem_iff _ _).mp hx q.1
    have hc := H.center
    change coord q x ≤ _
    unfold coord
    split <;> omega
  have hw : DependsOn (word β ν (rest a B)) {x | coord q x ≤ u - 2 * d} :=
    depends_word ν _ fun b => H.left b.val (Finset.mem_erase.mp b.property).1
  intro σ τ hh
  exact congrArg₂ (· * ·) (hz.mono hs hh) (hw hh)

theorem moving_depends (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (value β ν (B a)) {x | u + 2 * d ≤ coord q x} :=
  (depends_value (B a) ν).mono (fun x hx => H.right x hx)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
