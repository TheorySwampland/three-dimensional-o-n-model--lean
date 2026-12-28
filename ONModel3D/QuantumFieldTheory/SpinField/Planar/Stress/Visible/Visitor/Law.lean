module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Shift

/-!
# Local flux laws on a region

For the reflection argument the region is a half-space. After
continuation the region is all of space except the distinguished
point at the origin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading)

def above (ρ : ℝ) : Set (Point 2) := {x | ρ/2 < x 0}

def punctured : Set (Point 2) := {x | x ≠ 0}

structure Law (S : Set (Point 2)) (Δ : ℝ) (F : Reading) (T : Moving) : Prop where
  empty : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
    (∀ j, y j ∈ S) → ∀ (a : Fin 3) (g : RealTest) (p : Point 2) (r : ℝ), 0 < r →
    (∀ x, radius (x-p) ≤ r → x ∈ S) → Inside g p r →
    (∀ j, r < radius (y j - p)) → localFlux T l y g a = 0
  leg : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
    (∀ j, y j ∈ S) → ∀ (i : Fin m) (a : Fin 3) (g : RealTest) (p : Point 2) (r : ℝ),
    0 < r → (∀ x, radius (x-p) ≤ r → x ∈ S) → Inside g p r →
    (∀ᶠ x in 𝓝 (y i), g x = 1) → (∀ j, j ≠ i → r < radius (y j - p)) →
    localFlux T l y g a = legAction Δ (F m l) y i a

variable {m : ℕ} {y : Config 2 m} {p v : Point 2} {g : RealTest} {r : ℝ}

theorem away_origin (hp : r < radius p) (x : Point 2)
    (hx : radius (x-p) ≤ r) : x ∈ punctured := by
  intro he
  subst x
  rw [zero_sub, Geometry.radius_neg] at hx
  exact (not_le.mpr hp) hx

theorem avoids_iff :
    (∀ x, radius (x-p) ≤ r → x ∈ punctured) ↔ r < radius p := by
  refine ⟨fun h => lt_of_not_ge fun e => ?_, away_origin⟩
  exact h 0 (by simpa [Geometry.radius_neg] using e) rfl

theorem centered_iff :
    Function.Injective (withCenter y) ↔ Function.Injective y ∧ ∀ i, y i ∈ punctured := by
  rw [withCenter, Fin.cons_injective_iff]
  exact ⟨fun h => ⟨h.2, fun i e => h.1 ⟨i,e⟩⟩,
    fun h => ⟨fun ⟨i,e⟩ => h.2 i e,h.1⟩⟩

theorem eventually_above (hv : v 0 = 1) (ρ : ℝ) (y : Config 2 m) (p : Point 2) (r : ℝ) :
    ∀ᶠ t : ℝ in atTop, (∀ i, shift (t • v) y i ∈ above ρ) ∧
      ∀ x, radius (x - (p + t • v)) ≤ r → x ∈ above ρ := by
  apply Eventually.and (eventually_all.mpr ?_) ?_
  · intro i
    filter_upwards [eventually_gt_atTop (ρ/2 - y i 0)] with t ht
    change ρ / 2 < y i 0 + t * v 0
    rw [hv]
    linarith
  · filter_upwards [eventually_gt_atTop (ρ/2 + r - p 0)] with t ht
    intro x hx
    have he := (norm_le_pi_norm (x - (p + t • v)) 0).trans
      ((Collision.norm_le_radius _).trans hx)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hv, mul_one, Real.norm_eq_abs] at he
    change ρ/2 < x 0
    linarith [(abs_le.mp he).1]

theorem on_rim (hy : Function.Injective y) (hz : ∀ i, y i + v ≠ 0)
    (hp : r < radius (p + v)) (hg : Inside g p r) (hn : ∀ i, y i ∉ rim g) :
    ∀ᶠ w in 𝓝 v, ∀ x ∈ rim g,
      Function.Injective (withCenter (Fin.cons (x+w) (shift w y))) := by
  have ht : ∀ᶠ w in 𝓝 v, ∀ i, y i + w ≠ 0 :=
    eventually_all.mpr fun i =>
      ((show Continuous fun w => y i + w by fun_prop).tendsto v).eventually_ne (hz i)
  have hu : ∀ᶠ w in 𝓝 v, r < radius (p+w) :=
    (Geometry.continuous_radius.comp (show Continuous fun w => p+w by fun_prop)).continuousAt.eventually_const_lt hp
  filter_upwards [ht,hu] with w hw h x hx
  refine centered_iff.mpr ⟨Fin.cons_injective_iff.mpr ⟨?_,shift_injective hy w⟩,?_⟩
  · rintro ⟨i,hi⟩
    exact hn i ((show y i = x from add_right_cancel hi).symm ▸ hx)
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      apply away_origin h
      rw [displacement]
      exact (show radius (x-p) < r from hg (rim_subset _ hx)).le
    | succ i =>
      rw [Fin.cons_succ]
      exact hw i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
