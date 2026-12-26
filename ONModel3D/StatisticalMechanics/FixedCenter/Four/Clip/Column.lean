module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Basic
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Rows
import Mathlib.Tactic

/-! View a real path with several coordinates as a product of paths with one
coordinate. The reordering preserves the full mesh law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

def table (m : ℕ) (ι : Type) : Sample m ι ≃ᵐ (ι → Column m) where
  toFun := column
  invFun y j i := y i j ()
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (column (m := m) (ι := ι))
    unfold column
    fun_prop
  measurable_invFun := by
    change Measurable (fun y : ι → Column m => fun j i => y i j ())
    fun_prop

theorem X_column (W : Sample m ι) (i : ι) (k : ℕ) :
    X (column W i) k () = X W k i := by
  rw [X_apply,X_apply]
  rfl

theorem max_column (W : Sample m ι) (i : ι) :
    maximum (column W i) () = maximum W i := by simp only [maximum,X_column]

theorem χ_column (K : ℝ) (W : Sample m ι) (i : ι) :
    χ K (column W i) () = χ K W i := by rw [χ,χ,max_column]

theorem unit_preserving (m : ℕ) (Δ : ℝ) :
    MeasurePreserving (fun x : Fin m → ℝ => fun j (_ : Unit) => x j)
      (Measure.pi fun _ : Fin m => gaussianReal 0 Δ.toNNReal) (law m Unit Δ) := by
  have hp : MeasurePreserving (fun x : ℝ => fun _ : Unit => x)
      (gaussianReal 0 Δ.toNNReal) (step Unit Δ) :=
    (measurePreserving_funUnique (gaussianReal 0 Δ.toNNReal) Unit).symm _
  exact measurePreserving_pi _ _ (fun _ => hp)

theorem table_preserving (m : ℕ) (ι : Type) [Fintype ι] (Δ : ℝ) :
    MeasurePreserving (table m ι) (law m ι Δ)
      (Measure.pi fun _ : ι => law m Unit Δ) := by
  have hp := Convert.transpose_preserving (Fin m) ι (gaussianReal 0 Δ.toNNReal)
  exact (measurePreserving_pi _ _ (fun _ : ι => unit_preserving m Δ)).comp hp

theorem column_preserving [Fintype ι] (m : ℕ) (Δ : ℝ) (i : ι) :
    MeasurePreserving (fun W => column W i) (law m ι Δ) (law m Unit Δ) :=
  (measurePreserving_eval (fun _ : ι => law m Unit Δ) i).comp (table_preserving m ι Δ)

theorem independent (m : ℕ) (ι : Type) [Fintype ι] (Δ : ℝ) :
    iIndepFun (fun i W => column W i) (law m ι Δ) := by
  have hm (i : ι) := column_preserving m Δ i
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).measurable.aemeasurable)).mpr ?_
  simp only [(hm _).map_eq]
  exact (table_preserving m ι Δ).map_eq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
