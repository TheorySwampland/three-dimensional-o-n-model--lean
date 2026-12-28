module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Projection

/-! Differentiate at the actual layer, then restrict. Contracting the
error with t times the arc velocity kills the highest unknown term of
the bounded multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Finset Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter σ} {w : σ → ℝ} {m : ℕ}
  {v : σ → FormalMultilinearSeries ℝ ℝ E} {g : σ → FormalMultilinearSeries ℝ E E}
  {p : σ → FormalMultilinearSeries ℝ E F} {R : σ → FormalMultilinearSeries ℝ E (E →L[ℝ] F)}

theorem velocity_bound (hv : BoundedCoeff l v) (i : ℕ) :
    IsBoundedUnder (· ≤ ·) l (fun s => ‖euler (v s).coeff i‖) := by
  obtain ⟨C, hc⟩ := (hv.term_le i (fun _ => (1:ℝ))).isBoundedUnder_le
  refine ⟨i * C, eventually_map.mpr ?_⟩
  filter_upwards [eventually_map.mp hc] with s hs
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

theorem equation [CompleteSpace E] [CompleteSpace F]
    (h : Multiple l w (fun s => (p s).derivSeries - R s) g)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ w s)
    (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hp : BoundedCoeff l p) (hr : BoundedCoeff l R) (hg : BoundedCoeff l g)
    (hz : ∀ i < m, Tendsto (fun s => pull g v s i) l (𝓝 0)) :
    Tendsto (fun s => euler (pull p v s) m -
      coeffApply (pull R v s) (euler (v s).coeff) m) l (𝓝 0) := by
  let Q := fun s => (p s).derivSeries - R s
  have he (s : σ) : euler (pull p v s) m - coeffApply (pull R v s) (euler (v s).coeff) m =
      coeffApply (pull Q v s) (euler (v s).coeff) m := by
    rw [pull, chain _ (h₀ _)]
    simp only [Q, coeffApply, pull_sub, _root_.sub_apply, sum_sub_distrib]
    rfl
  simp only [he]
  rw [← show (∑ _i ∈ range (m+1), (0:F)) = 0 from sum_const_zero]
  apply tendsto_finsetSum
  intro i hi
  rcases eq_or_ne i m with rfl | hi'
  · simp only [Nat.sub_self, euler_zero, map_zero]
    exact tendsto_const_nhds
  have hi'' : i < m := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hi'
  have hu := pull_zero (m := i) h hw hn hv h₀ (bounded_sub (bounded_derivative hp) hr)
    hg (fun j hj => hz _ (hj.trans_lt hi''))
  exact hu.op_zero_isBoundedUnder_le (velocity_bound hv _)
    (fun L x => L x) (fun L x => L.le_opNorm x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
