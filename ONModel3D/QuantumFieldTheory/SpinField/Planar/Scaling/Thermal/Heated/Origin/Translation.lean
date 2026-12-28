module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Changing the center of the contracting magnetic word in the
heated law. Rounding the common translation once, before adding it
to all the sites, preserves the exact lattice identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Point Config)
open NonGaussian.Bridge.Arm (readCharge)
open Stress (position)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {T : ℕ → ℝ} {t : ℝ} {P Q : FieldLaw 2} {n : ℕ} {X : Config 2 n}

private theorem shifted {β : ℝ} (hb : 0 ≤ β) (l : Fin n → Bool)
    (x : Fin n → Site) (z : Site) :
    readCharge (XY.freeState β) (Sign.charge l (fun j => z + x j)) =
      readCharge (XY.freeState β) (Sign.charge l x) := by
  rw [Sign.read_eq,Sign.read_eq]
  refine Finset.sum_congr rfl fun a _ => congrArg (Sign.coefficient l a * ·) ?_
  have he := integral_translate z (XY.freeState β) (continuous_spinProduct (N := 2) a x)
  rw [(translationInvariant_iff _).mp (XY.freeState_stationary hb) z] at he
  exact he.symm

theorem translation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P)
    (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (l : Fin n → Bool) (hX : Function.Injective X) (z : Point 2) :
    Sign.cosine P l (fun j => z + X j) = Sign.cosine P l X := by
  let a (i) := reciprocal (u i) (h.pos i)
  have ha : Vanishing a := vanishing_reciprocal h.strict h.pos
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ hi =>
    Length.in_band hi
  let x (i) := Collision.cell (a i) ∘ X
  let y (i j) := Collision.cell (a i) z + x i j
  have hy : Function.Injective (fun j => z + X j) := fun _ _ he => hX (add_left_cancel he)
  have hh (v : Point 2) : Tendsto (fun i => position (a i) (Collision.cell (a i) v))
      atTop (𝓝 v) :=
    (Collision.tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hl : Tendsto (fun i => position (a i) ∘ y i) atTop (𝓝 (fun j => z + X j)) := by
    refine tendsto_pi_nhds.mpr fun j => ((hh z).add (hh (X j))).congr fun i => ?_
    funext k
    simp only [y,x,position,Function.comp_apply,Pi.add_apply,Int.cast_add,mul_add]
  refine tendsto_nhds_unique_of_eventuallyEq
    (Sign.moving hν hS hp ha hb h.heated l hy hl) (Sign.grid hν hS hp ha hb h.heated l hX) ?_
  filter_upwards [hb] with i hi
  exact congrArg (_ * ·) (shifted hi.1.le l (x i) (Collision.cell (a i) z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
