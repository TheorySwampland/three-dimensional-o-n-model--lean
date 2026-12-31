module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Linear

/-! A single column on the low space acts at every site by evaluation.
A common bound covers the unmarked and marked columns and all letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space point unit)
open Acceleration.Start (Source)
open scoped Classical

variable {A V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def along (J : A → V →L[ℝ] G) (x : Site) (a : A) : Sheet Site V →L[ℝ] G :=
  (J a).comp (Bundle.get (fun _ => V) x)

theorem along_apply (J : A → V →L[ℝ] G) (x : Site) (a : A) (v : Sheet Site V) :
    along J x a v = J a (v x) := rfl

theorem along_shift (J : A → V →L[ℝ] G) {v : Sheet Site V}
    (hv : ∀ x, v x = v 0) (z x : Site) (a : A) :
    along J (z+x) a v = along J x a v :=
  congrArg (J a) ((hv _).trans (hv _).symm)

variable [Fintype A]

def rowPrice (L : V →L[ℝ] G) (J : A → V →L[ℝ] G) (C : ℝ) :=
  max (max 1 ‖L‖) (max ‖J‖ C)

variable {κ : Type} {F : Frame κ} {u r C t : ℝ} {θ : Wide}
    {S : Source F u r θ (Sheet Site V)}

theorem uniform_rows (L : V →L[ℝ] Space F (r/2) r {0})
    (J : A → V →L[ℝ] Space F (r/2) r {0})
    (U W : A → Space F (r/2) r {0})
    (hs : ∀ x, S.column x = L.comp (Bundle.get (fun _ => V) x))
    (hj : ∀ v, ∑ a, J a v = L v)
    (hC : 0 ≤ C)
    (hw : ∑ a, W a = point θ (unit F (r/2) r {0}))
    (hu : ∑ a, U a = ∑ a, W a)
    (hd : ∀ a, ‖W a‖ ≤ C ∧ ‖U a - W a‖ ≤ C * ‖t‖) :
    Rows S (along J) (fun _ => U) (fun _ => W) (rowPrice L J C) C t := by
  refine ⟨⟨(le_max_left _ _).trans (le_max_left _ _),?_,?_,?_⟩,
    hC,fun _ a => (hd a).2,fun _ => hw,fun _ => hu,?_⟩
  · intro x
    rw [hs]
    exact ((L.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Bundle.get_norm (F := fun _ : Site => V) x))).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · intro x a
    refine ((J a).opNorm_comp_le _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (Bundle.get_norm (F := fun _ : Site => V) x)).trans
      ((norm_le_pi_norm J a).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact fun _ a => (hd a).1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro x v
    rw [hs]
    exact hj (v x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
