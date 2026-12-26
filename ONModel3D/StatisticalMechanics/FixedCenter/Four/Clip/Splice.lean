module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Column
import Mathlib.Tactic

/-! Replace one real coordinate through all time steps and keep the other
coordinates fixed. The resampling preserves the product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}
variable [DecidableEq ι] {i k : ι}

theorem column_splice (W : Sample m ι) (i : ι) (w : Column m) :
    column (splice W i w) = Function.update (column W) i w := by
  funext l j u
  by_cases he : l = i
  · subst l
    simp only [column,splice,Function.update_self]
  simp [column,splice,he]

theorem splice_column (W : Sample m ι) (i : ι) : splice W i (column W i) = W := by
  funext j
  exact Function.update_eq_self _ _

theorem continuous_splice (i : ι) :
    Continuous (fun p : Sample m ι × Column m => splice p.1 i p.2) := by
  refine continuous_pi fun j => continuous_pi fun k => ?_
  by_cases he : k = i
  · simp only [splice,he,Function.update_self]
    fun_prop
  simp only [splice, Function.update_of_ne he]
  fun_prop

theorem X_splice (W : Sample m ι) (i : ι) (w : Column m) (n : ℕ) :
    X (splice W i w) n = Function.update (X W n) i (X w n ()) := by
  funext k
  by_cases he : k = i
  · subst k
    simp only [X_apply,splice, Function.update_self]
  simp only [X_apply,splice, Function.update_of_ne he]

theorem innovation_splice (rev : Bool) (j : Fin m) (W : Sample m ι) (i : ι) (w : Column m) :
    innovation rev j (splice W i w) i = innovation rev j w () := by
  cases rev <;> simp only [innovation,Mesh.residual,↓reduceIte,Bool.false_eq_true,
    X_splice,Function.update_self]
  simp [splice]

theorem shift_splice (rev : Bool) (j : Fin m) (W : Sample m ι) (i : ι) (w : Column m) (r : ℝ) :
    Innovation.shift rev j i r (splice W i w) =
      splice W i (Innovation.shift rev j () r w) := by
  funext l k
  by_cases he : k = i
  · subst k
    simp [Innovation.shift,Innovation.direction,splice]
  simp [Innovation.shift,Innovation.direction,splice,he]

theorem maximum_splice (W : Sample m ι) (i : ι) (w : Column m) :
    maximum (splice W i w) i = maximum w () := by
  simp only [maximum,X_splice,Function.update_self]

theorem maximum_splice_other (W : Sample m ι) (hk : k ≠ i) (w : Column m) :
    maximum (splice W i w) k = maximum W k := by
  simp only [maximum,X_splice,Function.update_of_ne hk]

theorem χ_splice (K : ℝ) (W : Sample m ι) (i : ι) (w : Column m) :
    χ K (splice W i w) i = χ K w () := by simp only [χ,maximum_splice]

theorem χ_splice_other (K : ℝ) (W : Sample m ι) (hk : k ≠ i) (w : Column m) :
    χ K (splice W i w) k = χ K W k := by simp only [χ,maximum_splice_other W hk]

variable [Fintype ι]

theorem splice_preserving (m : ℕ) (Δ : ℝ) (i : ι) :
    MeasurePreserving (fun p : Sample m ι × Column m => splice p.1 i p.2)
      ((law m ι Δ).prod (law m Unit Δ)) (law m ι Δ) := by
  have hs := table_preserving m ι Δ
  have hp := hs.prod (MeasurePreserving.id (law m Unit Δ))
  have hh := (hs.symm _).comp ((Stiffness.Mark.measurePreserving_update (law m Unit Δ) i).comp hp)
  have he : (fun p : Sample m ι × Column m => splice p.1 i p.2) =
      fun p => (table m ι).symm (Function.update (table m ι p.1) i p.2) := by
    funext p
    exact (table m ι).eq_symm_apply.mpr (column_splice p.1 i p.2)
  rw [he]
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
