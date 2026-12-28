module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift the fixed neutral vectors to the kernel of all moving rows.
Use their values at the detector to solve for the central coordinates
with a single bounded correction for all exponential discounts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Green Resolvent Trajectory

section

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {A : X →L[ℝ] H}
    {n : ℕ} {U V : ℤ → H →L[ℝ] G} {W : X × Sequence G →L[ℝ] Sequence H}
    {γ C δ : ℝ}

/-- Read the defect of the constant neutral vector against each
moving equation. -/
def mismatch (n : ℕ) (U V : ℤ → H →L[ℝ] G) (A : X →L[ℝ] H) :=
  store n fun j => (V j - U j).comp A

theorem mismatch_apply (U V : ℤ → H →L[ℝ] G) (A : X →L[ℝ] H) (x : X)
    {j : ℤ} (hj : j.natAbs ≤ n) :
    mismatch n U V A x j = V j (A x) - U j (A x) := by
  rw [mismatch,store_apply,ite_eq_left (by omega : j.natAbs ≤ n+1)]
  rfl

theorem mismatch_bound (hA : ∀ x, R (A x) = L (A x)) (hδ : 0 ≤ δ)
    (he : Close (interval n) L R U V δ) (x : X) {j : ℤ} (hj : j.natAbs ≤ n) :
    ‖mismatch n U V A x j‖ ≤ δ * (‖A‖*‖x‖) := by
  have hh : (R - V j) (A x) - (L - U j) (A x) = -(V j (A x) - U j (A x)) := by
    rw [_root_.sub_apply,_root_.sub_apply,hA,sub_sub_sub_cancel_left,neg_sub]
  rw [mismatch_apply _ _ _ _ hj,← norm_neg,← hh]
  refine (norm_sub_le _ _).trans ((add_le_add ((R-V j).le_opNorm _) ((L-U j).le_opNorm _)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul (he _ (member.mpr hj)) (A.le_opNorm x) (norm_nonneg _) hδ

def adjust (n : ℕ) (U V : ℤ → H →L[ℝ] G)
    (W : X × Sequence G →L[ℝ] Sequence H) (A : X →L[ℝ] H) :=
  W.comp ((ContinuousLinearMap.inr ℝ X (Sequence G)).comp (mismatch n U V A))

/-- A moving homogeneous solution based on the constant neutral
vector. It has not yet been normalized by the actual detector. -/
def mode (n : ℕ) (U V : ℤ → H →L[ℝ] G)
    (W : X × Sequence G →L[ℝ] Sequence H) (A : X →L[ℝ] H) :=
  store n (fun _ => A) - adjust n U V W A

theorem homogeneous (hW : Solves P n U V W) (A : X →L[ℝ] H) (x : X)
    {i : ℤ} (hi : i.natAbs ≤ n) :
    observation U V i (mode n U V W A x) = 0 := by
  have ht : observation U V i (adjust n U V W A x) = mismatch n U V A x i :=
    (hW (0,mismatch n U V A x)).2 i hi
  rw [mode,_root_.sub_apply,map_sub,ht,mismatch_apply _ _ _ _ hi,sub_eq_zero]
  change V i (store n (fun _ => A) x (i+1)) - U i (store n (fun _ => A) x i) = _
  rw [store_apply,store_apply,ite_eq_left (by omega : (i+1).natAbs ≤ n+1),
    ite_eq_left (by omega : i.natAbs ≤ n+1)]

theorem adjust_bound (hA : ∀ x, R (A x) = L (A x)) (hδ : 0 ≤ δ)
    (he : Close (interval n) L R U V δ) (hγ : 0 ≤ γ)
    (hW : Trajectory.Estimate n W γ C) (x : X) (i : ℤ) :
    ‖adjust n U V W A x i‖ ≤ C * (δ * (‖A‖*‖x‖)) * discount γ i := by
  have hB : 0 ≤ δ * (‖A‖ * ‖x‖) := by positivity
  exact hW (0,mismatch n U V A x) _ hB ((norm_zero).le.trans hB)
    (fun j hj => (mismatch_bound hA hδ he x hj).trans
      (le_mul_of_one_le_right hB (discount_one hγ _))) i

theorem mode_bound (hA : ∀ x, R (A x) = L (A x)) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (he : Close (interval n) L R U V δ) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hW : Trajectory.Estimate n W γ C) (x : X) (i : ℤ) :
    ‖mode n U V W A x i‖ ≤ (1+C)*‖A‖*‖x‖ * discount γ i := by
  have ht : ‖store n (fun _ => A) x i‖ ≤ ‖A‖*‖x‖ * discount γ i := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (discount_one hγ i))
    rw [store_apply]
    split
    · exact A.le_opNorm _
    rw [norm_zero]
    positivity
  have hh := (adjust_bound hA hδ he hγ hW x i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h₁) hC) (discount_pos _ _).le)
  change ‖store n (fun _ => A) x i - adjust n U V W A x i‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add ht hh).trans_eq (by ring))

theorem center_bound (hA : ∀ x, R (A x) = L (A x)) (hD : ∀ x, D (A x) = x)
    (hδ : 0 ≤ δ) (he : Close (interval n) L R U V δ) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hW : Trajectory.Estimate n W γ C) :
    ‖1 - (D.comp (atLayer H 0)).comp (mode n U V W A)‖ ≤ ‖D‖ * C * δ * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hb := adjust_bound hA hδ he hγ hW x 0
  simp only [discount, Int.natAbs_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hb
  change ‖x - D (store n (fun _ => A) x 0 - adjust n U V W A x 0)‖ ≤ _
  rw [store_apply,ite_eq_left (by simp),map_sub,hD,sub_sub_cancel]
  exact (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring))

end

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {A : X →L[ℝ] H} {ρ : ℝ}

section
variable {n : ℕ} {U V : ℤ → H →L[ℝ] G} {W : X × Sequence G →L[ℝ] Sequence H}
    {Y : X →L[ℝ] Sequence H} {J : X →L[ℝ] X} {γ C δ : ℝ}

def offset (D : H →L[ℝ] X) (W : X × Sequence G →L[ℝ] Sequence H) :=
  ContinuousLinearMap.fst ℝ X (Sequence G) - (D.comp (atLayer H 0)).comp W

/-- Correct only the missing detector value, using a solution of
the homogeneous moving equations. -/
def impose (D : H →L[ℝ] X) (W : X × Sequence G →L[ℝ] Sequence H)
    (Y : X →L[ℝ] Sequence H) (J : X →L[ℝ] X) :=
  W + Y.comp (J.comp (offset D W))

theorem imposed (hW : Solves P n U V W)
    (hJ : ∀ x, D (Y (J x) 0) = x)
    (hY : ∀ x, ∀ i : ℤ, i.natAbs ≤ n → observation U V i (Y x) = 0) :
    Solves D n U V (impose D W Y J) := by
  intro f
  constructor
  · change D (W f 0 + Y (J (offset D W f)) 0) = _
    rw [map_add,hJ]
    change D (W f 0) + (f.1 - D (W f 0)) = f.1
    rw [add_comm,sub_add_cancel]
  intro i hi
  change observation U V i (W f + Y (J (offset D W f))) = _
  rw [map_add,hY _ i hi,(hW f).2 i hi, add_zero]

def fee (D : H →L[ℝ] X) (A : X →L[ℝ] H) (C : ℝ) :=
  C + (1+C)*‖A‖*(2*(1+‖D‖*C))

theorem imposed_bound (hA : ∀ x, R (A x) = L (A x)) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (he : Close (interval n) L R U V δ) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hW : Trajectory.Estimate n W γ C) (hJ : ‖J‖ ≤ 2) (D : H →L[ℝ] X) :
    Trajectory.Estimate n (impose D W (mode n U V W A) J) γ (fee D A C) := by
  intro f B hB hx hs i
  have hb := hW f B hB hx hs
  have hb₀ := hb 0
  simp only [discount, Int.natAbs_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hb₀
  have hd : ‖offset D W f‖ ≤ (1+‖D‖*C)*B := by
    change ‖f.1 - D (W f 0)‖ ≤ _
    rw [add_mul,one_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add hx (D.le_opNorm_of_le hb₀))
  have hj : ‖J (offset D W f)‖ ≤ 2*((1+‖D‖*C)*B) :=
    (J.le_opNorm _).trans (mul_le_mul hJ hd (norm_nonneg _) (by norm_num))
  have hm := (mode_bound hA hδ h₁ he hγ hC hW (J (offset D W f)) i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (discount_pos _ _).le)
  change ‖W f i + mode n U V W A (J (offset D W f)) i‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (hb i) hm).trans_eq ?_)
  unfold fee
  ring

end

variable {ι : Type*} {l : Filter ι} {δ : ι → ℝ} {n : ι → ℕ}
    {U V : ι → ℤ → H →L[ℝ] G} {W : ι → X × Sequence G →L[ℝ] Sequence H}

/-- Replace the provisional pin by the actual detector. Use a
single fixed discount to invert the matrix. The resulting inverse
then has estimates for all sufficiently small discounts. -/
theorem detector [CompleteSpace X] (hW : Solution l P n U V W ρ)
    (hA : ∀ x, R (A x) = L (A x)) (hD : ∀ x, D (A x) = x)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s)) :
    ∃ W', Solution l D n U V W' ρ := by
  let Y (s : ι) := mode (n s) (U s) (V s) (W s) A
  let good (s : ι) (J : X →L[ℝ] X) := (∀ x, D (Y s (J x) 0) = x) ∧ ‖J‖ ≤ 2
  have existsJ : ∀ᶠ s in l, ∃ J, good s J := by
    obtain ⟨C,hC,hb⟩ := hW.estimate _ (half_pos hW.positive) (half_lt_self hW.positive)
    have ht := (hd.const_mul (‖D‖*C)).mul_const ‖A‖
    rw [mul_zero,zero_mul] at ht
    filter_upwards [he,hb,ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with s hs hu hv
    exact Reference.Boundary.correction (D.comp (atLayer H 0)) (Y s)
      ((center_bound hA hD hs.1 hs.2 (half_pos hW.positive).le hC hu).trans hv)
  let J (s : ι) := Classical.epsilon (good s)
  have hj : ∀ᶠ s in l, good s (J s) := existsJ.mono fun _ hs => Classical.epsilon_spec hs
  refine ⟨fun s => impose D (W s) (Y s) (J s),?_,hW.positive,?_⟩
  · filter_upwards [hW.solves,hj] with s hs ht
    exact imposed hs ht.1 fun x _ hi => homogeneous hs A x hi
  intro γ hγ hr
  obtain ⟨C,hC,hb⟩ := hW.estimate γ hγ hr
  refine ⟨fee D A C,by unfold fee; positivity,?_⟩
  filter_upwards [he,hj,hb,hd.eventually_le_const zero_lt_one] with s hs ht hu hv
  exact imposed_bound hA hs.1 hv hs.2 hγ.le hC hu ht.2 D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
