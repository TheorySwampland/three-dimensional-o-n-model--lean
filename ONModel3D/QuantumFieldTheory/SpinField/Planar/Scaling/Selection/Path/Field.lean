module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Origin

/-! Evaluation of the analytic control operator on a moving polynomial.
The control operator is expanded at the actual zero-order table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Asymptotics Meet
open scoped Topology ENNReal

variable {ι E T F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {y : ι → E} {w : ι → ℝ} {k : ℕ}
    {Y : ι → FormalMultilinearSeries ℝ E T}

def origin (q : FormalMultilinearSeries ℝ E T) : T := q 0 (fun _ => 0)

def centered (q : FormalMultilinearSeries ℝ E T) : FormalMultilinearSeries ℝ E T :=
  fun j => if j = 0 then 0 else q j

@[simp] theorem centered_zero (q : FormalMultilinearSeries ℝ E T) : centered q 0 = 0 :=
  ite_eq_left rfl

theorem partialSum_split (q : FormalMultilinearSeries ℝ E T) (k : ℕ) (x : E) :
    q.partialSum (k+1) x = origin q + (centered q).partialSum (k+1) x := by
  have h0 : (fun _ : Fin 0 => x) = fun _ => (0 : E) := Subsingleton.elim _ _
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ', centered,
    Nat.succ_ne_zero, ite_eq_left, _root_.zero_apply, add_zero, h0, origin]
  exact add_comm _ _

theorem centered_bounded (h : BoundedCoeff l Y) :
    BoundedCoeff l (fun i => centered (Y i)) := by
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [centered_zero]
    exact isBigO_zero _ _
  simpa only [centered, ite_eq_right hj] using h j

theorem centered_jet (h : BoundedCoeff l Y) (hy : Tendsto y l (𝓝 0)) (n : ℕ) :
    jet (fun i => centered (Y i)) n y =O[l] fun i => ‖y i‖ := by
  have h₀ (i : ι) : jet (fun j => centered (Y j)) 0 y i = 0 := by
    simp only [jet_eq_sum, Nat.zero_add, Finset.sum_range_one, term, centered_zero,
      _root_.zero_apply]
  simpa only [h₀, sub_zero, Nat.zero_add, pow_one] using
    (centered_bounded h).tail hy (Nat.zero_le n)

/-- Substitution into the expansion of the control operator. -/
def substitute (p : FormalMultilinearSeries ℝ T F) (a : T)
    (q : FormalMultilinearSeries ℝ E T) : FormalMultilinearSeries ℝ E F :=
  (p.changeOrigin (origin q - a)).comp (centered q)

theorem field_error [CompleteSpace F] {W : T → F} {p : FormalMultilinearSeries ℝ T F}
    {a : T} {R : ℝ≥0∞} (h : HasFPowerSeriesOnBall W p a R) (hY : BoundedCoeff l Y)
    (hu : Tendsto (fun i => origin (Y i)) l (𝓝 a)) (hy : Tendsto y l (𝓝 0)) (n : ℕ) :
    (fun i => W (jet Y (n+1) y i) - jet (fun j => substitute p a (Y j)) n y i)
      =O[l] fun i => ‖y i‖ ^ (n+1) := by
  have hnorm := hy.norm
  rw [norm_zero] at hnorm
  obtain ⟨hq, htail⟩ := moving_expansion h hu
  have hc := centered_bounded hY
  have hv := centered_jet hY hy (n+1)
  have hv₀ := hv.trans_tendsto hnorm
  have ht := (htail _ hv₀ n).trans (hv.norm_left.pow (n+1))
  have hh := (hq.jet_sub n hv₀ ((centered_jet hY hy n).trans_tendsto hnorm)).trans
    (hc.tail hy (Nat.le_succ n))
  have hj := hc.compose hq (fun i => centered_zero _) hy n
  apply ((ht.add hh).add hj).congr_left
  intro i
  rw [sub_add_sub_cancel, sub_add_sub_cancel]
  exact congrArg (fun t => W t - _) (partialSum_split (Y i) (n+1) (y i)).symm

/-- A bounded multiplier identity for a moving table or drift implies
the evaluated differential estimate with a quadratic speed error. -/
theorem analytic_defect [CompleteSpace F] {W : T → E →L[ℝ] F}
    {p : FormalMultilinearSeries ℝ T (E →L[ℝ] F)} {a : T} {R : ℝ≥0∞}
    {g : ι → FormalMultilinearSeries ℝ E E} {q : ι → FormalMultilinearSeries ℝ E F}
    (h : HasFPowerSeriesOnBall W p a R) (hY : BoundedCoeff l Y)
    (hu : Tendsto (fun i => origin (Y i)) l (𝓝 a))
    (hm : Multiple l w (fun i => (q i).derivSeries - substitute p a (Y i)) g)
    (hg : BoundedCoeff l g) (hy : Tendsto y l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hz : Tendsto (fun i => (g i).partialSum (k+2) 0) l (𝓝 0)) :
    (fun i => fderiv ℝ ((q i).partialSum (k+2)) (y i) - W (jet Y (k+1) y i))
      =O[l] expense g (k+1) y w :=
  derivative_error hm hg hy hw hz (field_error h hY hu hy k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
