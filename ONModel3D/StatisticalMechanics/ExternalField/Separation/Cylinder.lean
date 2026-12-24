module

public import ONModel3D.StatisticalMechanics.ExternalField.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Axis

/-! Finite patterns with a nonnegative component along one axis. The other
components separate them, and folding the sign leaves these unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open MeasureTheory
open PhaseDiagram.Sign
open QuantumFieldTheory.SpinField.Critical.Replacement
open scoped InnerProductSpace

namespace Separation

variable {N : ℕ+} {a : Fin N} {S : Finset Site}

theorem height_unit (a : Fin N) (s : Spin N) : height (unit a) s = s.val a := by
  simp [height,unit,EuclideanSpace.inner_single_left]

theorem foot_apply {j : Fin N} (hj : j ≠ a) (s : Spin N) : foot (unit a) s j = s.val j := by
  simp [foot,unit,hj]

theorem foot_self (s : Spin N) : foot (unit a) s a = 0 := by
  rw [foot,height_unit]
  simp [unit]

theorem upper_apply {j : Fin N} (hj : j ≠ a) (s : Spin N) :
    (upper (unit a) s).val j = s.val j := by
  rw [← foot_apply hj,upper_foot,foot_apply hj]

theorem upper_of_nonneg {s : Spin N} (h : 0 ≤ height (unit a) s) : upper (unit a) s = s := by
  simp [upper,PhaseDiagram.Sign.flip,h]

/-- The patterns whose distinguished component is nonnegative. -/
def cap (a : Fin N) (S : Finset Site) : Set (Pattern N S) :=
  {η | ∀ x, 0 ≤ height (unit a) (η x)}

instance : CompactSpace ↥(cap a S) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold cap
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le continuous_const
    ((continuous_height _).comp (continuous_apply x))

/-- A site and a component other than the distinguished one. -/
abbrev Slot (a : Fin N) (S : Finset Site) : Type := ↥S × {j : Fin N // j ≠ a}

def coordinate (p : Slot a S) : C(↥(cap a S),ℝ) :=
  ⟨fun η => (η.val p.1).val p.2.val,(EuclideanSpace.proj p.2.val).continuous.comp
    (continuous_subtypeVal.comp ((continuous_apply p.1).comp continuous_subtypeVal))⟩

theorem abs_coordinate_le (p : Slot a S) (η : ↥(cap a S)) : |coordinate p η| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere (η.val p.1))

theorem coordinate_separates (η ξ : ↥(cap a S)) (h : η ≠ ξ) :
    ∃ p : Slot a S, coordinate p η ≠ coordinate p ξ := by
  by_contra! hn
  refine h (Subtype.ext (funext fun x => ?_))
  rw [← upper_of_nonneg (η.property x),← upper_of_nonneg (ξ.property x)]
  apply upper_of_foot
  ext j
  by_cases hj : j = a
  · rw [hj,foot_self,foot_self]
  · rw [foot_apply hj,foot_apply hj]
    exact hn (x,⟨j,hj⟩)

/-- Fold the signs of a configuration and read it on `S`. -/
def folded (a : Fin N) (S : Finset Site) : C(SpinConfiguration N,↥(cap a S)) :=
  ⟨fun σ => ⟨fun x => upper (unit a) (σ x.val),fun _ => height_upper _ _⟩,
    (continuous_pi fun x => (continuous_upper _).comp (continuous_apply x.val)).subtype_mk _⟩

theorem coordinate_folded (p : Slot a S) (σ : SpinConfiguration N) :
    coordinate p (folded a S σ) = (σ p.1.val).val p.2.val :=
  upper_apply p.2.property _

end Separation

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
