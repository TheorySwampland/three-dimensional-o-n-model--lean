module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Linear


/-! The same reparametrized layers supply every linear test, before any word size is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

open Finset PowerSeries WordJet Marginal Reference
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Actual.Update (Layers)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i j k m n N : ℕ} (u : ∀ i, Sampling X (i+1)) (V : ℕ → X → Layers A)
    (R : FormalMultilinearSeries ℝ X X)

def readings (k : ℕ) (L : Layers A →ₗ[ℝ] ℝ) (x : X) : Grade.Pair :=
  ∑ i ∈ range k, ∑ h : Fin (u i).n, L (V i ((u i).point h)) •
    (Coordinate.read 0 (ContinuousLinearMap.id ℝ ℝ) ((spike u i h).comp R) x,
      fun t => Coordinate.read 0 (ContinuousLinearMap.id ℝ ℝ) (spike u i h)
        (Coordinate.curve k R x t))

theorem linked (k : ℕ) (L : Layers A →ₗ[ℝ] ℝ) (x : X) :
    Grade.linked k (readings u V R k L x) :=
  Grade.linked.sum fun _ _ => Grade.linked.sum fun _ _ =>
    (Coordinate.comp _ _ _ _ _ _).smul _

theorem zeros (k : ℕ) (L : Layers A →ₗ[ℝ] ℝ) (x : X) :
    coeff 0 (readings u V R k L x).1 = 0 ∧ ∀ t, coeff 0 ((readings u V R k L x).2 t) = 0 := by
  simp only [readings,Prod.fst_sum,Prod.smul_fst,Prod.snd_sum,Prod.smul_snd,
    Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,Coordinate.read_zero,smul_zero,
    sum_const_zero,implies_true,and_self]

theorem left (k : ℕ) (L : Layers A →ₗ[ℝ] ℝ) (x : X) (j : ℕ) :
    coeff (j+1) (readings u V R k L x).1 = L (change u V R k x j) := by
  simp only [readings,Prod.fst_sum,Prod.smul_fst,map_sum,map_smul,Coordinate.read_succ,
    ContinuousLinearMap.id_apply,change,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem right (hV : ∀ j < k, Jet.Graded (j+1) (V j))
    (L : Layers A →ₗ[ℝ] ℝ) (x : X) (hj : j < k) (t : ℝ) :
    coeff (j+1) ((readings u V R k L x).2 t) = L (V j (Coordinate.curve k R x t)) := by
  simp only [readings,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,
    map_sum,map_smul,Coordinate.read_succ,ContinuousLinearMap.id_apply]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [← (hV j hj) (u j) (Coordinate.curve k R x t)]
    simp only [Jet.assemble,map_sum,map_smul,Function.comp_apply,spike_self,smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  intro i _ hi
  exact sum_eq_zero fun h _ => by rw [spike_other u h hi.symm];simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
