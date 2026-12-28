module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Definition

/-!
# Differences between parallel planes

Reflection positivity on two time slices gives the nonnegative quadratic
form of the second difference in their separation. Pointwise decrease
uses only this one-dimensional convexity and the upper bound at infinity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

/-- The transverse plane has its Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Distance across a gap of size t with transverse displacement r. -/
def gap (t r : ℝ) : ℝ := Real.sqrt (t ^ 2 + r ^ 2)

theorem gap_zero {t : ℝ} (ht : 0 ≤ t) : gap t 0 = t := by
  simp only [gap, sq, zero_mul, add_zero]
  exact Real.sqrt_mul_self ht

theorem gap_pos {t : ℝ} (ht : 0 < t) (r : ℝ) : 0 < gap t r := by
  unfold gap
  positivity

theorem gap_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (r : ℝ) :
    gap x r ≤ gap y r :=
  Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ hx h 2) _)

theorem continuous_gap (t : ℝ) : Continuous (gap t) :=
  (continuous_const.add (continuous_id.pow 2)).sqrt

def layer (t : ℝ) (u : Plane) : Point 2 := ![t, u 0, u 1]

theorem distance (x y : ℝ) (u v : Plane) :
    Interaction.radius (layer x u - planeFlip 0 (layer y v)) = gap (x + y) ‖u - v‖ := by
  rw [gap, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Interaction.radius, layer, Fin.sum_univ_three, Fin.sum_univ_two, planeFlip_apply,
    sub_neg_eq_add, Real.norm_eq_abs, PiLp.sub_apply, add_assoc]

variable {C : ℝ → ℝ}

/-- Difference of two parallel-plane kernels. -/
def diff (C : ℝ → ℝ) (t d r : ℝ) : ℝ := C (gap t r) - C (gap (t+d) r)

theorem second_nonneg (ha : Covariance.Axis C) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    {I : Type} [Fintype I] (u : I → Plane) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (diff C t d ‖u i - u j‖ - diff C (t+d) d ‖u i - u j‖) := by
  let w : I ⊕ I → Point 2 :=
    Sum.elim (layer (t / 2) ∘ u) (layer (t / 2 + d) ∘ u)
  let a : I ⊕ I → ℝ := Sum.elim c (-c)
  have hw (i : I ⊕ I) : 0 < w i 0 := by
    cases i
    · exact half_pos ht
    · exact add_pos_of_pos_of_nonneg (half_pos ht) hd
  have hh := ha _ w hw a
  simp only [Fintype.sum_sum_type, a, w, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, Function.comp_apply, distance, ← Finset.sum_add_distrib] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [show t / 2 + t / 2 = t by ring, show t / 2 + (t / 2 + d) = t + d by ring,
    show t / 2 + d + t / 2 = t + d by ring, show t / 2 + d + (t / 2 + d) = t + d + d by ring]
  unfold diff
  ring

theorem second_axis (ha : Covariance.Axis C) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    C (t + d) - C t ≤ C (t + d + d) - C (t + d) := by
  have h := second_nonneg ha ht hd (fun _ : Fin 1 => 0) (fun _ => 1)
  simp only [Fin.sum_univ_one, one_mul, diff, sub_self, norm_zero, gap_zero ht.le,
    gap_zero (add_nonneg ht.le hd), gap_zero (add_nonneg (add_nonneg ht.le hd) hd)] at h
  linarith only [h]

variable {P : FieldLaw 1} {B : ℝ}

theorem antitone (h : Covariance.Radial P C B) (ha : Covariance.Axis C) :
    AntitoneOn C (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  let d := y - x
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  let p (n : ℕ) := x + (n : ℝ) * d
  have hp (n : ℕ) : 0 < p n := by unfold p; positivity
  have he (n : ℕ) : p (n+1) = p n + d := by simp [p, add_mul, add_assoc]
  let a := C y - C x
  have hh (n : ℕ) : a ≤ C (p n + d) - C (p n) := by
    induction n with
    | zero => simp [a, p, d]
    | succ n ih =>
      rw [he]
      exact ih.trans (second_axis ha (hp n) hd)
  have h₁ (n : ℕ) : (n : ℝ) * a ≤ C (p n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using (h.bound _ (hp 0)).1
    | succ n ih =>
      rw [he, Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, hh n]
  by_contra! hne
  have ha' : 0 < a := sub_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (B / x / a)
  have hl : x ≤ p n := le_add_of_nonneg_right (by positivity)
  exact (not_lt.mpr ((h₁ n).trans ((h.bound _ (hp n)).2.trans
    (div_le_div_of_nonneg_left h.nonneg hx' hl)))) ((div_lt_iff₀ ha').mp hn)

theorem diff_nonneg (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (r : ℝ) : 0 ≤ diff C t d r :=
  sub_nonneg.mpr (antitone h ha (gap_pos ht r) (gap_pos (add_pos_of_pos_of_nonneg ht hd) r)
    (gap_mono ht.le (le_add_of_nonneg_right hd) _))

theorem continuous_diff (h : Covariance.Radial P C B) {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    Continuous (diff C t d) :=
  (h.continuous.comp_continuous (continuous_gap t) (fun x => gap_pos ht x)).sub
    (h.continuous.comp_continuous (continuous_gap (t+d))
      (fun x => gap_pos (add_pos_of_pos_of_nonneg ht hd) x))

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
