module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Path

/-! A first-order lattice expansion. Subtract the linear change calculated
at the initial mesh site and telescope twice. This controls arbitrary
displacements using only the nine mixed second differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Direction
open PhaseDiagram.Decay.Tensor (point point_apply point_sub)

def linear (b : Fin 3 → ℝ) : Point →L[ℝ] ℝ :=
  ∑ d, b d • EuclideanSpace.proj d

theorem linear_apply (b : Fin 3 → ℝ) (x : Point) :
    linear b x = ∑ d, b d * x d := by
  simp only [linear, sum_apply, smul_apply, smul_eq_mul]
  rfl

def slope (n : ℕ) (g : Site → ℝ) (u : Site) (d : Fin 3) : ℝ :=
  n * delta d g u

variable {n : ℕ} {C t : ℝ} {u v : Site}

private theorem linear_step (hn : 1 ≤ n) (g : Site → ℝ) (u w : Site) (d : Fin 3) :
    delta d (fun y => g y - linear (slope n g u) (point n y)) w =
      delta d g w - delta d g u := by
  have he : linear (slope n g u) (point n (Pi.single d 1)) = delta d g u := by
    rw [linear_apply, Finset.sum_eq_single d]
    · rw [point_apply,Pi.single_eq_same,Int.cast_one,slope]
      have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      field_simp
    · intro j _ h
      simp [point_apply,h]
    · simp
  unfold delta at *
  rw [sub_sub_sub_comm,← map_sub,← point_sub,add_sub_cancel_left,he]

theorem quadratic (hn : 1 ≤ n) (g : Site → ℝ) (hC : 0 ≤ C)
    (hv : dist (point n v) (point n u) ≤ t)
    (h : ∀ w, dist (point n w) (point n u) ≤ 4*t → ∀ d e,
      |delta d (delta e g) w| ≤ C/(n:ℝ)^2) :
    |g v - g u - linear (slope n g u) (point n v - point n u)| ≤ 18*C*t^2 := by
  let f := fun w => g w - linear (slope n g u) (point n w)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht := dist_nonneg.trans hv
  have h₁ (w : Site) (hw : dist (point n w) (point n u) ≤ 2*t) (d : Fin 3) :
      |delta d f w| ≤ 3 * (2*t*n) * (C/(n:ℝ)^2) := by
    rw [linear_step hn]
    exact variation hn (delta d g) (by positivity) hw fun y hy j =>
      h y (by linarith only [hy]) j d
  rw [map_sub,sub_sub_sub_comm]
  refine (variation hn f (by positivity) hv h₁).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
end
