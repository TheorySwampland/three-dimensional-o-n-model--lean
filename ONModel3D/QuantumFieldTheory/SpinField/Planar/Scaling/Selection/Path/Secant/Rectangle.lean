module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Fold

/-! A rectangular truncation of the Taylor expansion in the base point
and in the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {w : ι → ℝ}
    {φ : Family ι X E} {u : Family ι X X} {y : ι → X}

theorem bounded_finiteSum {p : ℕ → Family ι X E} (hp : ∀ i, BoundedCoeff l (p i)) (n : ℕ) :
    BoundedCoeff l (finiteSum p n) :=
  fun k => IsBigO.fun_sum (A := fun i s => p i s k) fun i _ => hp i k

theorem finite_jet (p : ℕ → Family ι X E) (n m : ℕ) (y : ι → X) (s : ι) :
    jet (finiteSum p n) m y s = ∑ i ∈ range n, jet (p i) m y s := by
  simp only [jet_eq_sum, term, finiteSum, sum_apply]
  exact sum_comm

theorem jet_add (p q : Family ι X E) (m : ℕ) (y : ι → X) (s : ι) :
    jet (p+q) m y s = jet p m y s + jet q m y s := by
  simp only [jet_eq_sum, term, Pi.add_apply, FormalMultilinearSeries.add_apply, _root_.add_apply,
    sum_add_distrib]

theorem derivative_jet (φ : Family ι X E) (m : ℕ) (y : ι → X) (s : ι) (v : X) :
    jet (derivative φ) m y s v =
      ((φ s).changeOriginSeries 1).partialSum (m+1) (y s) (fun _ => v) := by
  let L := (continuousMultilinearCurryFin1 ℝ X E).toContinuousLinearEquiv.toContinuousLinearMap
  change jet (fun i => L.compFormalMultilinearSeries ((φ i).changeOriginSeries 1)) m y s v = _
  rw [linear_jet]
  rfl

def rectangle (φ : Family ι X E) (u : Family ι X X) (m n : ℕ) (y : ι → X) (s : ι) : E :=
  ∑ j ∈ range (n+1), ((φ s).changeOriginSeries (j+1)).partialSum (m+1) (y s)
    (fun _ => jet u m y s)

theorem rectangle_bound (hφ : BoundedCoeff l φ) (hu : Order l w 1 u) (hw : Tendsto w l (𝓝 0))
    (hy : Tendsto y l (𝓝 0)) (m n : ℕ) :
    (fun s => jet (increment φ u n) m y s - rectangle φ u m n y s) =O[l]
      fun s => ‖y s‖ ^ (m+1) := by
  have hc := bounded_finiteSum (fun i => (coefficient_order hφ hu hw i).bounded hw) n
  have hv := hu.bounded hw
  have hder : BoundedCoeff l (derivative φ) := bounded_deriv hφ
  have ha := action (bounded_add hder (apply_bounded hc hv)) hv hy m
  have hb := apply_bound (action hc hv hy m) (hv.jet_le hy m)
  simp only [mul_one] at hb
  have ht : (fun s => ∑ i ∈ range n, (jet (coefficient φ u i) m y s
      (jet u m y s) (jet u m y s) - ((φ s).changeOriginSeries (i+2)).partialSum
        (m+1) (y s) (fun _ => jet u m y s))) =O[l] fun s => ‖y s‖ ^ (m+1) :=
    IsBigO.fun_sum (A := fun i s => jet (coefficient φ u i) m y s (jet u m y s) (jet u m y s) -
      ((φ s).changeOriginSeries (i+2)).partialSum (m+1) (y s) (fun _ => jet u m y s))
      fun i _ => coefficient_jet hφ hv hy m i
  refine ((ha.add hb).add ht).congr_left fun s => ?_
  rw [rectangle, sum_range_succ' (fun j => ((φ s).changeOriginSeries (j+1)).partialSum
    (m+1) (y s) (fun _ => jet u m y s))]
  simp only [increment, jet_add, derivative_jet, _root_.add_apply, _root_.sub_apply,
    finite_jet, sum_apply, sum_sub_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
end
