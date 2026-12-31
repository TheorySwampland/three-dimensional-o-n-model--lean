module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Determinant


/-! Eliminate the signal on a neighborhood of zero. No bound
on the uncut recurrence is assumed in the unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


open Matrix
open scoped Matrix

variable [DecidableEq ι] {v : ι → ℕ → ℝ} {d : ℕ → ℝ}

def solves (A : ι → ι → ℕ → ℝ) (u v : ι → ℕ → ℝ) (d f : ℕ → ℝ) : Prop :=
  ∃ w : ι → ℕ → ℝ,
    (∀ i n, w i n = u i n + ∑ j, delay (A i j) (w j) n) ∧
    (∀ n, f n = d n + ∑ j, delay (v j) (w j) n)

theorem identity (hA : ∀ i j, fast (A i j))
    (hu : ∀ i, fast (u i)) (hv : ∀ i, fast (v i))
    (hd : fast d) (h : solves A u v d f) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (pencil A t).det * series f t =
        (pencil A t).det * series d t +
        t * ∑ i, ∑ j, (pencil A t).adjugate i j * (series (v i) t * series (u j) t) := by
  obtain ⟨w,hw,hf⟩ := h
  filter_upwards [signal_absolute hu hA hw,Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht h
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at h
  have he := pencil_solve A t (fun i => series (u i) t) (fun i => series (w i) t)
    (fun i => forced_sum ((hu i).absolute h.le)
      (fun j => (hA i j).absolute h.le) ht (hw i))
  rw [forced_sum (hd.absolute h.le) (fun j => (hv j).absolute h.le) ht hf,
    mul_add,mul_left_comm (pencil A t).det t,Finset.mul_sum]
  refine congrArg (_ + ·) (congrArg (t * ·) (sum_congr rfl fun i _ => ?_))
  have hi := congrFun he i
  rw [Pi.smul_apply,smul_eq_mul] at hi
  rw [mul_left_comm,← hi,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
