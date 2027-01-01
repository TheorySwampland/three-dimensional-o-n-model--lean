module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Inverse

/-! Correct each microscopic word by a graph in the kernel of every compatible exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Finset
open scoped Classical

variable {I E V : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : I → V →L[ℝ] ℝ) (J : V →L[ℝ] E) (U : I → E) (R : I → V)

def adjustment (x : V) := J x - ∑ i, p i x • U i

def adjusted (i : I) := U i + adjustment p J U (R i)

variable {p R}

theorem Dual.recover (h : Dual p R) (x : V) :
    ∑ i, p i x • adjusted p J U R i = J x := by
  have hh : ∑ i, p i x • (∑ j, p j (R i) • U j) = ∑ j, p j x • U j := by
    simp only [smul_sum,smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_smul]
    have he := congrArg (p j) (h x)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    rw [he]
  have he : ∑ i, p i x • J (R i) = J x := by
    simpa only [map_sum,map_smul] using congrArg J (h x)
  simp only [adjusted,adjustment,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib,he,hh]
  rw [add_comm,sub_add_cancel]

def Compatible (p : I → V →L[ℝ] ℝ) (J : V →L[ℝ] E) (U : I → E) (O : E →L[ℝ] ℝ) :=
  ∀ x, ∑ i, O (U i) * p i x = O (J x)

variable {J U} {O : E →L[ℝ] ℝ}

theorem Compatible.same (h : Compatible p J U O) (R : I → V) (i : I) :
    O (adjusted p J U R i) = O (U i) := by
  rw [adjusted,adjustment,map_add,map_sub,map_sum,← h (R i)]
  simp only [map_smul,smul_eq_mul,mul_comm (p _ _),sub_self,add_zero]

theorem Compatible.total (h : Compatible p J U O) (R : I → V) :
    O (∑ i, adjusted p J U R i) = O (∑ i, U i) := by
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => h.same R i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
