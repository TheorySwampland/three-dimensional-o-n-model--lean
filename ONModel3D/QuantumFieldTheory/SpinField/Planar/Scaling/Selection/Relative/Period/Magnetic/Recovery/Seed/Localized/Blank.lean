module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Read
import Mathlib.Tactic.Linarith

/-! With no central letters the inserted law is unchanged and the packed input is exactly the vacuum graph jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Initial.Place (blank)
open Cylinder (extent)
open Slot (point)
variable {A : Type} [Fintype A]

theorem empty_test (law : Letter.Pattern A → Jet ℂ n) (u : Site) :
    insertAt law (X := ∅) (fun _ => 1) u = law := by
  funext t
  have he : ∀ D : Finset Site, ∀ h : t.1 ⊆ D, D = t.1 →
      sumOn law (fun _ : ↥D → A => 1) t h = law t := by
    intro D h hd
    subst D
    have hi (x : ↥t.1 → A) : Meet.Reading.project h x = x := rfl
    simp only [sumOn,hi,one_mul,sum_filter,sum_ite_eq',mem_univ,ite_true]
  exact he _ subset_union_left (by simp [StatisticalMechanics.move])

theorem empty_fits (h₀ : 0 ≤ q) :
    (scale F j).val * (extent ∅ + q) ≤ q := by
  have hz : extent ∅ = 0 :=
    le_antisymm (Cylinder.extent_le _ le_rfl fun _ hi => (notMem_empty _ hi).elim)
      (Cylinder.extent_nonneg _)
  rw [hz,zero_add]
  exact mul_le_of_le_one_left h₀ (scale_le_one _ _)

theorem void_product (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (L : Layout F q q 0) (V : Fin 0 → Values n (Mass F q)) :
    multiply n (L.product η hA hq) V = Power.pure 1 (point η (blank F q)) := by
  have he : V = fun i => Power.pure (1 : Jet ℂ n) (point η (blank F q)) :=
    funext fun i => Fin.elim0 i
  rw [he,pure_slots,prod_const_one,Layout.product_point]
  rfl

theorem empty_pack (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (A → Mass F q)) (hf : (scale F j).val * (extent ∅ + q) ≤ q) :
    pack η hA hq U ∅ j hf (fun _ => 1) = Power.pure 1 (point η (blank F q)) := by
  let I := ↥(∅ : Finset Site) → A
  let _ : Unique I := inferInstanceAs (Unique (↥(∅ : Finset Site) → A))
  refine expand_ext fun f => ?_
  rw [pack,evaluate_vector,Fintype.sum_unique (ι := I),one_mul]
  exact congrArg (fun V => evaluate V f) (void_product (η := η) hA hq _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
