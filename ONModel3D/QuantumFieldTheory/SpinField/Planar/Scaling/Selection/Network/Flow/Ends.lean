module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Part
import Mathlib.Tactic.Positivity

/-! Finite templates at a sphere, chains of marked spheres, and the arms which
connect a new point with the scale of a diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

/-- A word of magnetic points in the unit frame. -/
structure Pattern where
  size : ℕ
  point : Fin size → Point 2
  color : Fin size → Fin 2

instance : Mul Spacing := ⟨fun a b => ⟨a.val*b.val,mul_pos a.property b.property⟩⟩

theorem spacing_mul (a b : Spacing) : (a*b).val = a.val*b.val := rfl

theorem measurable_spacing_mul (a : Spacing) : Measurable fun b : Spacing => a*b :=
  (measurable_subtypeVal.const_mul a.val).subtype_mk

/-- Place a word at a sphere. Every point has the unit `τ R`. -/
def Pattern.at (t : Pattern) (τ : Spacing) (q : Sphere) : Family :=
  ⟨t.size,fun i => .inl (q.1 + q.2.val • t.point i,τ*q.2,t.color i)⟩

theorem Pattern.measurable_at (t : Pattern) (τ : Spacing) : Measurable (t.at τ) := by
  refine (measurable_mk t.size).comp (measurable_pi_iff.mpr fun i => measurable_inl.comp ?_)
  refine Measurable.prodMk ?_ (((measurable_spacing_mul τ).comp measurable_snd).prodMk measurable_const)
  exact measurable_fst.add ((measurable_subtypeVal.comp measurable_snd).smul_const (t.point i))

/-- A chain with `n` spheres which begins at a given sphere. -/
def ring (q : Sphere) : ℕ → Family
  | 0 => ⟨0,Fin.elim0⟩
  | n+1 => ⟨1,fun _ => .inr (q.1,q.2,n)⟩

theorem measurable_ring : Measurable fun q : Sphere × ℕ => ring q.1 q.2 := by
  refine measurable_from_prod_countable_left fun n => ?_
  cases n with
  | zero => exact measurable_const
  | succ n =>
    refine (measurable_mk 1).comp (measurable_pi_iff.mpr fun _ => measurable_inr.comp ?_)
    exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

/-- Change the radius of a sphere. -/
def resize (a : Spacing) (q : Sphere) : Sphere := (q.1,a*q.2)

theorem measurable_resize (a : Spacing) : Measurable (resize a) :=
  measurable_fst.prodMk ((measurable_spacing_mul a).comp measurable_snd)

/-- An integer power of the scale. -/
def dial (B : Spacing) (n : ℤ) : Spacing := ⟨B.val^n,zpow_pos B.property n⟩

/-- Marked spheres which lead from a sphere to a template near its center.
There are `j` marks, and the template sits below all of them. -/
def arm (B τ : Spacing) (t : Pattern) (q : Sphere) (j : ℕ) : Family :=
  join (ring (resize (dial B (-(j:ℤ))) q) j) (t.at τ (resize (dial B (-(j+1:ℤ))) q))

theorem measurable_arm (B τ : Spacing) (t : Pattern) :
    Measurable fun q : Sphere × ℕ => arm B τ t q.1 q.2 := by
  have h (j : ℕ) : Measurable fun q : Sphere => arm B τ t q j := by
    have h₁ : Measurable fun q : Sphere => ring (resize (dial B (-(j:ℤ))) q) j :=
      measurable_ring.comp ((measurable_resize (dial B (-(j:ℤ)))).prodMk (measurable_const (a := j)))
    have h₂ : Measurable fun q : Sphere => t.at τ (resize (dial B (-(j+1:ℤ))) q) :=
      (t.measurable_at τ).comp (measurable_resize (dial B (-(j+1:ℤ))))
    exact measurable_join.comp (h₁.prodMk h₂)
  exact measurable_from_prod_countable_left h

/-- Marked spheres which lead from a sphere to a template far outside. -/
def reachOut (B τ : Spacing) (t : Pattern) (q : Sphere) (j : ℕ) : Family :=
  join (ring (resize B q) j) (t.at τ (resize (dial B (j+1:ℤ)) q))

theorem measurable_reachOut (B τ : Spacing) (t : Pattern) :
    Measurable fun q : Sphere × ℕ => reachOut B τ t q.1 q.2 := by
  have h (j : ℕ) : Measurable fun q : Sphere => reachOut B τ t q j := by
    have h₁ : Measurable fun q : Sphere => ring (resize B q) j :=
      measurable_ring.comp ((measurable_resize B).prodMk (measurable_const (a := j)))
    have h₂ : Measurable fun q : Sphere => t.at τ (resize (dial B (j+1:ℤ)) q) :=
      (t.measurable_at τ).comp (measurable_resize (dial B (j+1:ℤ)))
    exact measurable_join.comp (h₁.prodMk h₂)
  exact measurable_from_prod_countable_left h

/-- The finite templates of one elimination: inner and outer words with
their coefficients in a basis of the eliminated band. -/
structure Ends (κ : Type*) where
  count : ℕ
  inner : Fin count → Pattern
  outer : Fin count → Pattern
  right : κ → Fin count → ℝ
  left : κ → Fin count → ℝ
  unit : Spacing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
