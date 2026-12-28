module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Ray

/-! The lattice tensor obtained by subtracting a scalar primitive
from the three diagonal entries. Its divergence and its trace have
exact finite-radius formulas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

abbrev Tensor := Fin 3 → Fin 3 → Site → ℝ

def flux (T : Tensor) (j : Fin 3) : Site → ℝ := divergence (fun i => T i j)

def subtract (T : Tensor) (q : Site → ℝ) (i j : Fin 3) (x : Site) : ℝ :=
  T i j x - if i = j then q x else 0

def trace (T : Tensor) (x : Site) : ℝ := ∑ i, T i i x

theorem trace_subtract (T : Tensor) (q : Site → ℝ) (x : Site) :
    trace (subtract T q) x = trace T x - 3 * q x := by
  simp [trace, subtract, Finset.sum_sub_distrib]

theorem flux_subtract (T : Tensor) (q : Site → ℝ) (j : Fin 3) (x : Site) :
    flux (subtract T q) j x = flux T j x - delta j q x := by
  have he (i : Fin 3) : delta i (subtract T q i j) x =
      delta i (T i j) x - if i = j then delta j q x else 0 := by
    by_cases h : i = j
    · subst i
      simp [delta, subtract]
      abel
    · simp [delta, subtract, h]
  simp only [flux, divergence, he, Finset.sum_sub_distrib]
  simp

def corrected (T : Tensor) (j : Fin 3) (R : ℕ) : Tensor :=
  subtract T (primitive (flux T) j R)

theorem trace_corrected (T : Tensor) (j : Fin 3) (R : ℕ) (x : Site)
    (h : trace T x = 0) :
    trace (corrected T j R) x = -3 * primitive (flux T) j R x := by
  rw [corrected, trace_subtract, h, zero_sub, neg_mul]

theorem flux_corrected (T : Tensor) (j : Fin 3) (R : ℕ) (i : Fin 3) (x : Site) :
    flux (corrected T j R) i x =
      flux T i (endPoint j R x) + error (flux T) j R i x := by
  rw [corrected, flux_subtract, gradient]
  abel

theorem estimate (T : Tensor) (j : Fin 3) (R : ℕ) (i : Fin 3) (x : Site)
    {B : ℕ → ℝ}
    (h : ∀ r < R, let y := middle j r x
      |pair (frame i j y) (flux T) (loop i j y)| ≤ B r) :
    |flux (corrected T j R) i x| ≤
      |flux T i (endPoint j R x)| + ∑ r ∈ Finset.range R, B r := by
  rw [flux_corrected]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  unfold error
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r hr => h r (Finset.mem_range.mp hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference
end
