module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Read

/-! # One-step periodic ratios as translated whole-plane readings -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open StatisticalMechanics PhaseDiagram UniqueCFT.Entropy Matrix
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row)
open Cylinder.High (Torus)
open Recovery.Plane.Sheet.Mirror (gate)
open Recovery.Plane.Sheet.Mirror.Assembly (kernel expansion)
open Recovery.Plane.Sheet.Mirror.Time (translate)
open scoped Classical

variable {n : ℕ} {L b d : ℕ+} {s : Finset Bit}

/-- With a translated horizontal section, the ratio is the translated
reading of the same matrix on the corresponding periodic configuration. -/
theorem ratio_matrixPeriod_word (a : Flat.Section b d)
    (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt a) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) (u : Torus L b d → Bits n) (t : ℤ) :
    Chess.ratio (Flat.layer n b d) (matrixPeriod (sectionAt a) hfit M)
        (Cycle.row u (t : ZMod L.val)) (Cycle.row u ((t : ZMod L.val) + 1)) =
      translate t (kernel M)
        (extendPeriod (Cylinder.High.box L b d) (fun p => canonical n (u (p.1, p.2 + a)))) := by
  let U := Cycle.row u (t : ZMod L.val)
  let V := Cycle.row u ((t : ZMod L.val) + 1)
  let ω := shift (Pi.single 0 t)
    (extendPeriod (Cylinder.High.box L b d) (fun p => canonical n (u (p.1, p.2 + a))))
  have hs (m : ℤ) : Cylinder.High.box L b d (Pi.single 0 m) = ((m : ZMod L.val), 0) := by
    let z : Site := Pi.single 0 m
    change ((z 0 : ZMod L.val), ((z 1 : ZMod b.val), (z 2 : ZMod d.val))) = _
    simp [z]
  have hp (z : Sweep.Site) : Cylinder.High.box L b d (place z) = (0, sectionAt 0 z) := by
    simp [Cylinder.High.box, place, sectionAt]
  have h₀ (z : Sweep.Site) : ω (place z) = canonical n (U (sectionAt a z)) := by
    simp [ω, shift, extendPeriod, hs, hp, U, Cycle.row, sectionAt]
  have h₁ (z : Sweep.Site) :
      ω (place z + Pi.single 0 1) = canonical n (V (sectionAt a z)) := by
    simp [ω, shift, extendPeriod, hs, hp, V, Cycle.row, sectionAt]
  let K := Flat.layer n b d
  have hu (x y : Row s) : (unitPeriod (sectionAt a) hfit x y * K) U V =
      if hitPeriod (sectionAt a) hfit x U then K (writePeriod (sectionAt a) y U) V else 0 :=
    unitPeriod_mulVec (sectionAt a) hfit x y (fun w => K w V) U
  change Chess.ratio K (matrixPeriod (sectionAt a) hfit M) U V = kernel M ω
  simp only [Chess.ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, hu, ite_div, zero_div, kernel,
    expansion, Equiv.refl_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (M x y * ·) ?_
  exact (value_layer_ratio a (gate x y) hfit hq h₀ h₁).symm

/-- At the unshifted section the finite ratio is exactly the canonical torus reading. -/
theorem ratio_matrixPeriod_word_zero (hfit : ∀ j ∈ s, j.2 < n)
    (hq : Set.InjOn (sectionAt (0 : Flat.Section b d)) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (M : Matrix (Row s) (Row s) ℂ) (u : Torus L b d → Bits n) (t : ℤ) :
    Chess.ratio (Flat.layer n b d) (matrixPeriod (sectionAt (0 : Flat.Section b d)) hfit M)
        (Cycle.row u (t : ZMod L.val)) (Cycle.row u ((t : ZMod L.val) + 1)) =
      translate t (kernel M) (extendPeriod (Cylinder.High.box L b d) (canonical n ∘ u)) := by
  have he : (fun p : Torus L b d => canonical n (u (p.1, p.2 + 0))) = canonical n ∘ u := by
    funext p
    rcases p with ⟨j, i⟩
    simp
  rw [← he]
  exact ratio_matrixPeriod_word 0 hfit hq M u t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
