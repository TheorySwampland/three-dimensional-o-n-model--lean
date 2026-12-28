module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path

/-!
# Discrete first-order Taylor expansion of a translated reading
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

/-- The three coefficients are linear in the reading, before taking a mirror norm. -/
def linearPart (u : Site) (X : Observable) : Observable :=
  ∑ i : Fin 3, (u i : ℝ) • incr (step i) X

def remainder (u : Site) (X : Observable) : Observable :=
  shift u X - X - linearPart u X

theorem linearPart_zero (X : Observable) : linearPart 0 X = 0 := by
  simp [linearPart]

theorem remainder_zero (X : Observable) : remainder 0 X = 0 := by
  simp [remainder, linearPart_zero]

theorem linearPart_add_step (u : Site) (X : Observable) (i : Fin 3) :
    linearPart (u + step i) X = linearPart u X + incr (step i) X := by
  unfold linearPart
  simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [step_other (Ne.symm hj), Int.cast_zero, zero_smul]
  · simp

theorem remainder_diff (u : Site) (X : Observable) (i : Fin 3) :
    remainder (u + step i) X - remainder u X =
      shift u (incr (step i) X) - incr (step i) X := by
  rw [remainder, linearPart_add_step, remainder, incr, shift_sub, shift_shift]
  abel

theorem InBox.linearPart (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν)
    (u : Site) : InBox ν (r+1) (linearPart u X) :=
  InBox.sum fun i _ => (hX.difference hν i).smul _

theorem InBox.remainder (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) {u : Site} (hu : u ∈ box r) : InBox ν (r+r) (remainder u X) :=
  ((hX.move hν hu).sub (hX.enlarge (by omega))).sub ((hX.linearPart hν u).enlarge (by omega))

/-- No interpolation of the cell membership is used. Both differences
on the right act on the same local reading. -/
theorem remainder_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hr : 0 < r) (hs : r+r+1 ≤ s) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ box r, ∀ i j,
      mirror ν (shift u (incr (step j) (incr (step i) X))) s ≤ B)
    {u : Site} (hu : u ∈ box r) : mirror ν (remainder u X) s ≤ 9 * (r : ℝ)^2 * B := by
  have hstep (v : Site) (hv : v ∈ box r) (i : Fin 3) :
      mirror ν (remainder (v + step i) X - remainder v X) s ≤ 3 * r * B := by
    rw [remainder_diff]
    let Y := incr (step i) X
    have hy := hX.difference hν i
    have hF (w : Site) (hw : w ∈ box r) : InBox ν s (shift w Y) :=
      (hy.move hν hw).enlarge (by omega)
    have he (w : Site) (hw : w ∈ box r) (j : Fin 3) (_ : w + step j ∈ box r) :
        mirror ν (shift (w + step j) Y - shift w Y) s ≤ B := by
      rw [← shift_shift, ← shift_sub]
      exact h w hw i j
    simpa only [shift_zero] using path_le hν hF hB he hv
  have hF (w : Site) (hw : w ∈ box r) : InBox ν s (remainder w X) :=
    (hX.remainder hν hr hw).enlarge (by omega)
  have hu' := path_le hν hF (B := 3 * r * B) (by positivity)
    (fun w hw i _ => hstep w hw i) hu
  rw [remainder_zero, sub_zero] at hu'
  exact hu'.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
