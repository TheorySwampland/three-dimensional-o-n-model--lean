module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Adjustment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The limit of the averaged reading for nets whose physical size only
converges. The mesh is changed on subsequences so that the size is exact,
and the value does not depend on the subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Stress.Fixed
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}

/-- A realization with a net whose physical size converges. -/
structure WideRow (S : LatticeFamily) (Q : FieldLaw 2) (y : Config 2 n) (t : Spacing)
    extends Row S Q y where
  ℓ : ℕ → ℝ
  size : Tendsto (fun j => (a j).val * ℓ j) atTop (𝓝 t.val)

/-- Convergence for nets of exact size implies convergence for all nets of
the limiting size. -/
theorem widen (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    {y : Config 2 n} {t : Spacing} {V : ℝ} (F : Length.Band → Spacing → ℝ → (Fin n → Site) → ℝ)
    (h : ∀ r : NetRow S Q y t, Tendsto (fun j => F (r.b j) (r.z j) (r.ℓ j) (r.w j)) atTop (𝓝 V))
    (r : WideRow S Q y t) :
    Tendsto (fun j => F (r.b j) (r.z j) (r.ℓ j) (r.w j)) atTop (𝓝 V) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  have ht : 0 < t.val := t.property
  have hreal := Infrared.Transit.Grid.subsequence r.real hs
  let d (j : ℕ) : Spacing :=
    if hp : 0 < r.ℓ (s j) then ⟨t.val/r.ℓ (s j),div_pos ht hp⟩ else r.a (s j)
  have hsize := r.size.comp hs
  have hpos : ∀ᶠ j in atTop, 0 < r.ℓ (s j) := by
    filter_upwards [hsize.eventually_const_lt ht] with j hj
    exact pos_of_mul_pos_right hj (r.a (s j)).property.le
  have hd : ∀ᶠ j in atTop, (d j).val * r.ℓ (s j) = t.val := hpos.mono fun j hj => by
    have : d j = ⟨t.val/r.ℓ (s j),div_pos ht hj⟩ := dite_eq_left hj
    rw [this]
    exact div_mul_cancel₀ _ hj.ne'
  have hratio : Tendsto (fun j => (d j).val / ((r.a ∘ s) j).val) atTop (𝓝 1) := by
    have h₁ := hsize.inv₀ ht.ne' |>.const_mul t.val
    rw [mul_inv_cancel₀ ht.ne'] at h₁
    refine h₁.congr' ((hd.and hpos).mono fun j hj => ?_)
    have ha : (r.a (s j)).val ≠ 0 := (r.a (s j)).property.ne'
    have hℓ := hj.2.ne'
    simp only [Function.comp_apply]
    rw [← hj.1]
    field_simp
  obtain ⟨k,hk,hreal'⟩ := hreal.change_mesh hS hg hη hc hratio
  refine ⟨k,?_⟩
  have hk' := hk.tendsto_atTop
  exact h {
    b := (r.b ∘ s) ∘ k, a := d ∘ k, z := (r.z ∘ s) ∘ k, w := fun j => r.w (s (k j))
    real := hreal'
    near := by
      have h₁ := (hratio.comp hk').smul ((r.near.comp hs).comp hk')
      rw [one_smul] at h₁
      refine h₁.congr fun j => ?_
      funext i
      simp only [Function.comp_apply]
      ext m
      change ((d (k j)).val / (r.a (s (k j))).val) *
          ((r.a (s (k j))).val * (r.w (s (k j)) i m : ℝ)) =
        (d (k j)).val * (r.w (s (k j)) i m : ℝ)
      have ha : (r.a (s (k j))).val ≠ 0 := (r.a (s (k j))).property.ne'
      field_simp
    ℓ := fun j => r.ℓ (s (k j)), exact := hk'.eventually hd }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
