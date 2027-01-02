module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Shadow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the omitted convolution terms when passing from the true covariance series to a pair of finite signed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Interpolation (whole)
open scoped Classical

variable {k d n : ℕ} {C₀ D E r : ℝ}

section

def count (k : ℕ) : ℝ := ((k+1:ℕ):ℝ)

theorem count_pos (k : ℕ) : 0 < count k := by unfold count; positivity

theorem bound {f : ℕ → ℝ} (hn : n ≤ k) (hC : 0 ≤ C₀)
    (h : ∀ j ≤ n, |f j| ≤ C₀) :
    |∑ j ∈ range (n+1), f j| ≤ count k * C₀ := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
    h i (mem_range_succ_iff.mp hi)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hn)) hC

theorem beyond {f : ℕ → ℝ} (hn : n ≤ k) (hC : 0 ≤ C₀)
    (h : ∀ j ≤ k, n < j → |f j| ≤ C₀) :
    |(∑ j ∈ range (k+1), f j) - ∑ j ∈ range (n+1), f j| ≤ count k * C₀ := by
  have hi := range_mono (Nat.succ_le_succ hn)
  rw [← sum_sdiff_eq_sub hi]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
    h i (mem_range_succ_iff.mp (mem_sdiff.mp hi).1)
      (lt_of_not_ge fun e => (mem_sdiff.mp hi).2 (mem_range_succ_iff.mpr e))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have h₀ := card_le_card (sdiff_subset (s := range (k+1)) (t := range (n+1)))
  rw [card_range] at h₀
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) hC

theorem triangle (k : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ range (k+1), ∑ i ∈ range (d+1), f i (d-i)) =
      ∑ i ∈ range (k+1), ∑ j ∈ range (k-i+1), f i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,sum_range_succ (n := k+1) (f := fun i => f i (k+1-i)),
      ← add_assoc,← sum_add_distrib]
    conv_rhs => rw [sum_range_succ]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (by simp)
    have hu := mem_range_succ_iff.mp hi
    rw [sum_range_succ (n := k.succ-i),show k.succ-i = k-i+1 by omega]

theorem omit_high (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 0 ≤ C₀) (f : ℕ → ℕ → ℝ)
    (h : ∀ i ≤ k, ∀ j ≤ k, |f i j| ≤ C₀*r^(i+j)) :
    |(∑ i ∈ range (k+1), ∑ j ∈ range (k+1), f i j) -
      (∑ d ∈ range (k+1), ∑ i ∈ range (d+1), f i (d-i))| ≤
       count k * (count k * (C₀*r^(k+1))) := by
  rw [triangle,← sum_sub_distrib]
  have hk := count_pos k
  refine bound le_rfl (by positivity) fun i hi => beyond (Nat.sub_le k i) (by positivity)
    fun j hj ht => (h i hi j hj).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (by omega)) hC

end

section

variable {F G : Direction}

theorem product (hr : 0 ≤ r) (hr' : r ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ i ≤ k, |coeff i F| ≤ D*r^i) (hg : ∀ i ≤ k, |coeff i G| ≤ E*r^i) :
    |whole k F * whole k G - whole k (F*G)| ≤
      count k * (count k * (D*E*r^(k+1))) := by
  have h := omit_high (k := k) hr hr' (mul_nonneg hD hE)
    (fun i j => coeff i F * coeff j G) (by
      intro i hi j hj
      rw [abs_mul,pow_add,mul_mul_mul_comm D]
      exact mul_le_mul (hf i hi) (hg j hj) (abs_nonneg _) (by positivity))
  unfold whole
  rw [sum_mul]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  exact h

theorem quantity (hr : 0 ≤ r) (hr' : r ≤ 1) (hD : 0 ≤ D)
    (hf : ∀ i ≤ k, |coeff i F| ≤ D*r^i) : |whole k F| ≤ count k*D :=
  bound le_rfl hD fun i hi => (hf i hi).trans
    (mul_le_of_le_one_right hD (pow_le_one₀ hr hr'))

theorem truncate (hr : 0 ≤ r) (hr' : r ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ i ≤ k, |coeff i F| ≤ count k*D*r^i) (hg : ∀ i ≤ k, |coeff i G| ≤ E*r^i)
    (ht : |C₀ - whole k F| ≤ count k*(count k*(D*r^(k+1)))) :
    |C₀ * whole k G - whole k (F*G)| ≤
      2*count k^3*D*E*r^(k+1) := by
  have hk := count_pos k
  refine (abs_sub_le _ (whole k F * whole k G) _).trans ?_
  rw [← sub_mul,abs_mul]
  refine (add_le_add (mul_le_mul ht (quantity hr hr' hE hg) (abs_nonneg _) (by positivity))
    (product hr hr' (mul_nonneg hk.le hD) hE hf hg)).trans_eq ?_
  ring

end

section

variable {Ω : Type} {U : (Ω → Direction) → Direction} {g : Ω → Direction}
    {R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ} {f : Ω → ℝ}

section

def total (R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ range (k+1), R i

def reading (R : (Ω → ℝ) →ₗ[ℝ] ℝ) (f v : Ω → ℝ) := R (v*f) * R 1 - R v * R f

def Terms (k : ℕ) (U : (Ω → Direction) → Direction)
    (R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ g : Ω → Direction, ∀ d ≤ k,
    coeff d (U g) = ∑ i ∈ range (d+1), R (d-i) (fun z => coeff i (g z))

theorem total_apply (R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) (v : Ω → ℝ) :
    total R k v = ∑ i ∈ range (k+1), R i v := by rw [total,LinearMap.sum_apply]

theorem Terms.constant (h : Terms k U R) (f : Ω → ℝ) (hd : d ≤ k) :
    coeff d (U (fun z => C (f z))) = R d f := by
  rw [h _ _ hd,sum_eq_single_of_mem 0 (by simp)]
  · simp only [Nat.sub_zero,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
  intro i _ hi
  have he : (fun z => coeff i (C (f z))) = 0 := by
    funext z
    simp [coeff_C,hi]
  rw [he,map_zero]

theorem Terms.real (h : Terms k U R) (f : Ω → ℝ) :
    whole k (U (fun z => C (f z))) = total R k f := by
  rw [whole,total_apply]
  exact sum_congr rfl fun _ hi => h.constant f (mem_range_succ_iff.mp hi)

theorem Terms.moment (h : Terms k U R) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hg : ∀ i ≤ k, ∀ j ≤ k, |R j (fun z => coeff i (g z))| ≤ D*r^(i+j)) :
    ∀ d ≤ k, |coeff d (U g)| ≤ count k*D*r^d := by
  intro d hd
  rw [h g d hd,mul_assoc]
  refine bound hd (by positivity) fun i hi => ?_
  exact (hg i (hi.trans hd) _ ((Nat.sub_le ..).trans hd)).trans_eq
    (by rw [Nat.add_sub_of_le hi])

theorem Terms.rect (h : Terms k U R) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hg : ∀ i ≤ k, ∀ j ≤ k, |R j (fun z => coeff i (g z))| ≤ D*r^(i+j)) :
    |total R k (fun z => whole k (g z)) - whole k (U g)| ≤
      count k*(count k*(D*r^(k+1))) := by
  have hx : (fun z => whole k (g z)) = ∑ i ∈ range (k+1), (fun z => coeff i (g z)) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  have he : whole k (U g) =
      ∑ d ∈ range (k+1), ∑ i ∈ range (d+1), R (d-i) (fun z => coeff i (g z)) :=
    sum_congr rfl fun _ hd => h _ _ (mem_range_succ_iff.mp hd)
  rw [hx,map_sum,he]
  simp only [total_apply]
  exact omit_high hr hr' hD _ hg

end

section

open Actual.Ancestor.Insert (pair)

structure Priced (R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ) (g : Ω → Direction) (k : ℕ) (D r : ℝ) : Prop where
  row : ∀ f : Ω → ℝ, (∀ z, |f z| ≤ 1) → ∀ i ≤ k, |R i f| ≤ D*r^i
  marked : ∀ f : Ω → ℝ, (∀ z, |f z| ≤ 1) → ∀ i ≤ k, ∀ j ≤ k,
    |R j (fun z => coeff i (g z) * f z)| ≤ D*r^(i+j)

theorem Terms.approx (h : Terms k U R) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : ∀ i ≤ k, |R i f| ≤ D*r^i)
    (hg : ∀ i ≤ k, ∀ j ≤ k, |R j (fun z => coeff i (g z))| ≤ D*r^(i+j)) :
    |total R k (fun z => whole k (g z)) * total R k f -
      whole k (U g * U (fun z => C (f z)))| ≤ 2*count k^3*D*D*r^(k+1) := by
  rw [← h.real f]
  refine truncate hr hr' hD hD (h.moment hD hr hg) ?_ (h.rect hD hr hr' hg)
  intro i hi
  rw [h.constant f hi]
  exact hf i hi

theorem whole_constant (g : Ω → Direction) (f : Ω → ℝ) (k : ℕ) :
    (fun z => whole k (g z * C (f z))) = (fun z => whole k (g z)) * f := by
  funext z
  simp only [whole,coeff_mul_C,Pi.mul_apply,sum_mul]

theorem Terms.covariance (h : Terms k U R) (hp : Priced R g k D r)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : ∀ z, |f z| ≤ 1) :
    |reading (total R k) f (fun z => whole k (g z)) - whole k (pair U f g)| ≤
      4*count k^3*D^2*r^(k+1) := by
  have h₀ : ∀ z : Ω, |(1 : Ω → ℝ) z| ≤ 1 := by simp
  have h₁ := h.approx (g := fun z => g z * C (f z)) hD hr hr' (hp.row _ h₀)
    (by simp only [coeff_mul_C]; exact hp.marked f hf)
  rw [whole_constant] at h₁
  simp only [Pi.one_apply,map_one] at h₁
  have h₂ := h.approx (g := g) hD hr hr' (hp.row f hf)
    (by simpa only [Pi.one_apply,mul_one] using hp.marked _ h₀)
  have hs (X Y : Direction) : whole k (X-Y) = whole k X - whole k Y := by
    simp only [whole,map_sub,sum_sub_distrib]
  rw [reading,pair,hs,sub_sub_sub_comm]
  exact ((abs_sub ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel
end
