module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A microscopic tensor amount per lattice cell is converted to
a physical density before observing the spins. Reading the same
amounts at a new mesh gives the cubic factor exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

def density (a : ℕ → Spacing) (X : ℕ → Table) : ℕ → Table :=
  fun k i j σ => ((a k).val^3)⁻¹ * X k i j σ

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X : ℕ → Table}
    {F U : Entries} {r : ℝ} {Q : FieldLaw 2}

private theorem entry_scale (hr : 0 < r) (hp : 0 < profile Q r) (k : ℕ)
    (b : Length.Band) (z : Spacing) {n : ℕ} (l : Fin n → Fin 2)
    (w : Fin n → Site) (i j : Fin 3) :
    entry b (zoomUnit z hp) (density (zoomMesh r hr ∘ a) X k i j) l w =
      r^3 * ((Real.sqrt (profile Q r))⁻¹)^n * entry b z (density a X k i j) l w := by
  have hW (σ : Ω) : density (zoomMesh r hr ∘ a) X k i j σ = r^3 * density a X k i j σ := by
    simp only [density,Function.comp_apply,zoomMesh,Dilation.mesh,mul_pow,inv_pow,mul_inv,inv_inv,
      mul_assoc]
  simp only [entry,hW,mul_assoc (r^3),integral_const_mul,zoomUnit,mul_pow]
  ring

theorem density_follows (ha : Vanishing a) (hr : 0 < r) (hp : 0 < profile Q r)
    (h : Reads b a z (density a X) F)
    (h' : Reads b (zoomMesh r hr ∘ a) (fun k => zoomUnit (z k) hp)
      (density (zoomMesh r hr ∘ a) X) U) (i j : Fin 3) :
    Sphere.Follows Q (fun n l y x => F n l y i j x) (fun n l y x => U n l y i j x) r := by
  intro n l y x hi
  let w := fun k => Collision.cell (zoomMesh r hr (a k)) ∘ relative y x
  have hw : Tendsto (fun k => position (zoomMesh r hr (a k)) ∘ w k) atTop
      (𝓝 (relative y x)) :=
    Equator.Magnetic.rounded_limit (zoomMesh_vanishing ha hr) tendsto_const_nhds
  have he (k : ℕ) : w k = Collision.cell (a k) ∘ relative (r • y) (r • x) := by
    funext t
    simp only [w,Function.comp_apply,relative,Contact.cell_zoom hr,smul_sub,Pi.smul_apply]
  have hw' : Tendsto (fun k => position (a k) ∘ w k) atTop
      (𝓝 (relative (r • y) (r • x))) := by
    simp only [he]
    exact Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have hi' : Function.Injective (Fin.cons (r • x) (r • y)) := by
    have hs : (Fin.cons (r • x) (r • y) : Config 2 (n+1)) =
        fun t => r • (Fin.cons x y : Config 2 (n+1)) t := by
      funext t
      cases t using Fin.cases <;> rfl
    rw [hs]
    exact fun _ _ heq => hi (smul_right_injective _ hr.ne' heq)
  have ht := (h.limit l hi' i j hw').const_mul (r^3 * ((Real.sqrt (profile Q r))⁻¹)^n)
  exact tendsto_nhds_unique_of_eventuallyEq (h'.limit l hi i j (w := w) hw) ht
    (Eventually.of_forall fun k => entry_scale (X := X) (a := a) hr hp k (b k) (z k) l (w k) i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
end
