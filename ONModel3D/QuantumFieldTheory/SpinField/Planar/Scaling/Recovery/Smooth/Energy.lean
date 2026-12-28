module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Row

/-!
# Quadratic cost of the smooth replacement

Pair the error weights with their own two-point potential. Its
oscillation is controlled by the translation estimate for entire
rows. The box normalization cancels the remaining volume factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing}
    {u : Site → ℝ} {H C ε r A : ℝ}

def potential (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (u : Site → ℝ) (x : Site) : ℝ :=
  ∑ y ∈ board a, u y * twoPoint ν (y-x)

private theorem potential_bound (hν : IsFreeBoundaryState betaChi ν)
    (hu : ∀ y, |u y| ≤ H) (x : Site) (hx : x ∈ board a) :
    |potential ν a u x| ≤ H * (144 * slidingConstant * boxSum ν (meshRadius a)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hH := (abs_nonneg _).trans (hu x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (board_row hν a hx) hH)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by
    have hn := Threshold.twoPoint_nonneg hν (y-x)
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (hu y) hn

private theorem potential_change (hu : ∀ y, |u y| ≤ H)
    (x x' : Site) (hx : ∑ y ∈ board a, |twoPoint ν (y-x') - twoPoint ν (y-x)| ≤
      ε * boxSum ν (meshRadius a)) :
    |potential ν a u x - potential ν a u x'| ≤ H * (ε * boxSum ν (meshRadius a)) := by
  rw [abs_sub_comm, potential, potential, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx ((abs_nonneg _).trans (hu x)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hu y) (abs_nonneg _)

private theorem form_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (u : Site → ℝ) (t : ℝ) :
    spinForm ν (board a) (fun x => t * u x) =
      t^2 * ∑ x ∈ board a, u x * potential ν a u x := by
  simp only [spinForm, potential, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change t * u x * (t * u y) * twoPoint ν (y-x) = _
  ring

def cost (A C : ℝ) : ℝ :=
  2197 * A^2 * (1000001*C+1) * (C + 144 * slidingConstant)

theorem cost_pos (hA : 0 < A) (hC : 0 < C) : 0 < cost A C := by
  have := slidingConstant_pos
  unfold cost
  positivity

theorem Cover.energy {ι : Type} [Fintype ι] (T : Cover ι r)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : a.val ≤ r/4) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ A * Critical.amplitude ν (meshRadius a))
    (hr : ∀ x x' : Site, dist (location a x) (location a x') ≤ 4*r →
      ∑ y ∈ board a, |twoPoint ν (y-x') - twoPoint ν (y-x)| ≤ ε * boxSum ν (meshRadius a))
    {V : Finset Site} {w : Site → ℝ} {b : ι → ℝ}
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' cube) (hw : ∀ x ∈ V, |w x| ≤ C)
    (hb : ∀ y, |T.expand a (T.coefficient a V w) y - T.expand a b y| ≤ ε) :
    spinForm ν (board a) (fun x => t * T.difference a V w b x) ≤ cost A C * ε := by
  let H := 1000001*C+1
  let X := boxSum ν (meshRadius a)
  have hH : 0 < H := by unfold H; positivity
  have hX : 0 < X := Threshold.boxSum_pos hν _
  have hK := slidingConstant_pos
  have hd := T.difference_bound ha hC hV hw (fun y => (hb y).trans hε')
  have he := T.dual_bound ha hC (show 0 ≤ H * (ε * X) by positivity) hV hw hε hb
    (potential ν a (T.difference a V w b)) (potential_bound hν hd)
    (fun x y hxy => potential_change hd x y (hr x y hxy))
  rw [form_eq]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg _)).trans ?_
  have hc : 0 ≤ C * (H * (ε * X)) + ε * (H * (144 * slidingConstant * X)) :=
    by positivity
  refine (mul_le_mul (pow_le_pow_left₀ ht hu 2)
    (mul_le_mul_of_nonneg_right (board_card a) hc)
    (mul_nonneg (Nat.cast_nonneg _) hc) (sq_nonneg _)).trans_eq ?_
  have hbase : Critical.amplitude ν (meshRadius a) ^ 2 * ((meshRadius a:ℝ)^3 * X) = 1 :=
    amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg (meshRadius_pos a)
  calc
    _ = cost A C * ε * (Critical.amplitude ν (meshRadius a) ^ 2 *
        ((meshRadius a:ℝ)^3 * X)) := by
          unfold cost H
          ring
    _ = _ := by rw [hbase,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
