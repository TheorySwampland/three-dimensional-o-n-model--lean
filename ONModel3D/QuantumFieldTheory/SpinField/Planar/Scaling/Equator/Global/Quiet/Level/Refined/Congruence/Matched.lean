module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Charge
import Mathlib.Tactic.Linarith

/-! Match the levels of two meshes without identifying their
fine tiles. The projected energies agree if the corresponding
separated cuts have equal increments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Finset
open Refined.Valuation (Strips Grid four)

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {a : Strips ι} {a' : Strips ι'} {p : Grid ι} {p' : Grid ι'}
    {f g : Finset ι → ℝ} {f' g' : Finset ι' → ℝ}
    {S : Finset ι} {S' : Finset ι'}
    {R : Finset ι → Finset ι' → Prop}

structure Matched (R : Finset ι → Finset ι' → Prop)
    (a : Strips ι) (a' : Strips ι') (f : Finset ι → ℝ) (f' : Finset ι' → ℝ) : Prop where
  last : a.last = a'.last
  level : ∀ {S S'}, R S S' → ∀ k, R (a.level k S) (a'.level k S')
  two : ∀ {S S'}, R S S' → ∀ k, R (a.two k S) (a'.two k S')
  paid : ∀ {S S'}, R S S' → ∀ k,
    four f (a.level k S) (a.below k S) (a.level (k+1) S) =
    four f' (a'.level k S') (a'.below k S') (a'.level (k+1) S')

namespace Matched

theorem strip (m : Matched R a a' f f') (h : R S S') :
    a.project f S - f S = a'.project f' S' - f' S' := by
  rw [a.telescope,a'.telescope,m.last]
  exact sum_congr rfl fun k _ => m.paid h k

theorem pass (m : Matched R a a' f f')
    (he : ∀ {T T'}, R T T' → g T - f T = g' T' - f' T') (h : R S S') :
    a.project g S - f S = a'.project g' S' - f' S' := by
  have hh : a.project (g-f) S = a'.project (g'-f') S' := by
    rw [Strips.project,Strips.project,m.last]
    exact congrArg₂ (· + ·) (he (m.level h 0))
      (sum_congr rfl fun k _ => congrArg₂ (· - ·) (he (m.two h k)) (he (m.level h k)))
  rw [Strips.project_sub,Strips.project_sub,Pi.sub_apply,Pi.sub_apply] at hh
  linarith only [hh,m.strip h]

theorem energy (hx : Matched R p.x p'.x f f') (hy : Matched R p.y p'.y f f')
    (hz : Matched R p.z p'.z f f') (h : R S S') :
    p.energy f S = p'.energy f' S' := by
  have he : p.project f S - f S = p'.project f' S' - f' S' :=
    hx.pass (fun hm => hy.pass (fun ht => hz.strip ht) hm) h
  rw [Grid.energy,Grid.energy,Pi.sub_apply,Pi.sub_apply]
  linarith only [he]

end Matched
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
