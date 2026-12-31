module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Increment

/-! The density of a signed functional on a finite window is its
Riesz representative on the window subspace. Nested windows give
the usual martingale relation, with no positivity requirement on
the functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk) (L : Module.Dual ℝ (regular hk)) (S : Finset Site)

def ratio (x : ↥S → A) := L ⟨_,regular_word e S x⟩ / entries q S x

def table := cylinder hk (ratio e L S)

theorem table_local : Supported S (table e L S) :=
  (source hk).localize_expand (Subset.refl _) _

theorem charge (f : (↥S → A) → ℝ) : L (cylinder hk f) =
    ∑ x, entries q S x * ratio e L S x * f x := by
  have he : cylinder hk f = ∑ x, f x • (⟨_,regular_word e S x⟩ : regular hk) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    rfl
  rw [he,map_sum]
  exact sum_congr rfl fun x _ => by
    rw [ratio,map_smul,smul_eq_mul,mul_div_cancel₀ _ ((source hk).positive S x).ne',mul_comm]

theorem pairing (x : regular hk) (hx : Supported S x) : ⟪x.val,(table e L S).val⟫ = L x := by
  let f := fun a => (source hk).average S a x.val
  have he : cylinder hk f = x := by
    rw [Supported,Sample.localize_apply,Sample.projection] at hx
    exact Subtype.ext hx
  rw [← he,charge]
  change ⟪(Hilbert.tests q).expand S f,(table e L S).val⟫ = _
  rw [Tests.expand,sum_inner]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left,inner_average hk,mul_comm (f y)]
  change entries q S y * (source hk).average S y ((Hilbert.tests q).expand S (ratio e L S)) * f y = _
  rw [Sample.average_expand (source hk) (Subset.refl _)]
  rfl

def restrictTo (hk : K.push q = q) (S : Finset Site) (x : Hilbert q) :=
  cylinder hk (fun a => (source hk).average S a x)

theorem restrict_eq (x : Hilbert q) : (restrictTo hk S x).val = (source hk).localize S x := by
  rw [Sample.localize_apply,Sample.projection]
  rfl

theorem project_local (x : Hilbert q) : Supported S (restrictTo hk S x) :=
  (source hk).localize_expand (Subset.refl _) _

theorem full (x : Hilbert q) : ⟪x,(table e L S).val⟫ = L (restrictTo hk S x) := by
  rw [← pairing e L S _ (project_local ..)]
  rw [restrict_eq]
  rw [localize_inner hk,show (source hk).localize S (table e L S).val = _ from table_local e L S]

theorem restriction {T : Finset Site} (h : S ⊆ T) :
    (source hk).localize S (table e L T).val = (table e L S).val := by
  apply ext_inner_left ℝ
  intro x
  rw [← localize_inner hk,full e L S]
  have ht : Supported T (restrictTo hk S x) := (source hk).localize_expand h _
  rw [← restrict_eq]
  exact pairing e L T _ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
