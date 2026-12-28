module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Growth

/-!
# The transverse kernel after one marked extraction
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace


open Positive.Plane (matrix field)
open Stiffness.Slab (kernel)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem bridge_pin (J : V → V → ℝ) (q b : V → ℝ) {f : (V → ℝ) → ℝ} (hf : Continuous f)
    (r : V → ℝ) :
    bridge J q b f r = ∑ i, q i * ∑ j, b j * path J (Mark.pin f j) i r := by
  have h : (fun i t => b i * f t) = fun i t => ∑ j, b j * Mark.pin f j i t := by
    funext i t
    simp [Mark.pin]
  have hc (j i : V) : Continuous (fun t => b j * Mark.pin f j i t) :=
    continuous_const.mul (Mark.continuous_pin hf j i)
  rw [bridge, h]
  refine Finset.sum_congr rfl fun i _ => congrArg (q i * ·) ?_
  rw [Mark.path_sum Finset.univ hc]
  exact Finset.sum_congr rfl fun j _ => Mark.path_const_mul _ (Mark.continuous_pin hf j) i r

theorem bridge_vacuum (x y : E → V) (L : E → ℝ) (a b q : V → ℝ) :
    bridge (matrix x y L) q b (Predict.vacuum (matrix x y L) (field a 0)) 1 =
      Positive.Plane.Z x y L a 0 * ∑ i, q i * ∑ j, b j * kernel (N := 2) 0 1 x y L a i j := by
  rw [bridge_pin _ _ _ Predict.continuous_vacuum, Finset.mul_sum]
  have hz := Positive.Plane.Z_pos x y L a 0
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm _ (q i), Finset.mul_sum (a := Positive.Plane.Z x y L a 0)]
  refine congrArg (q i * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Positive.Plane.K_parallel, Predict.openKernel, Positive.Plane.vacuum_one,
    mul_left_comm _ (b j), mul_div_cancel₀ _ hz.ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end

/-!
# At least one transverse leg reaches the transverse field

Take one transverse leg. It either hits the field, or removes
another transverse leg. In the latter case the remaining word
still has odd transverse degree. The two paths can then be
extracted in reverse order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace

open Predict (continuous_shell vacuum_nonneg)
open Positive.Plane (field)

variable {V ι : Type} [Fintype V] {J : V → V → ℝ} {h g : V → SpinSpace 2}
    {q : V → ℝ}

variable [DecidableEq V] {b : V → ℝ}

theorem exchange (hJ : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hg : ∀ i, 0 ≤ g i 0) (n : ℕ) (r : V → ℝ) :
    bridge J q q (fun t => n * bridge J q b (power J g q (n-1)) t) r ≤
      bridge J q b (power J g q (n+1)) r := by
  have hc : Continuous (power J g q (n-1)) := continuous_power _
  rw [bridge_const J q q _ (continuous_bridge _ _ _ hc), bridge_comm J q q q b hc]
  have he := congrFun (bridge_const J q b (n : ℝ) (continuous_bridge J q q hc)) r
  change (n : ℝ) * bridge J q b (bridge J q q (power J g q (n-1))) r ≤ _
  rw [← he]
  refine bridge_mono hn hq hb (continuous_const.mul (continuous_bridge _ _ _ hc))
    (continuous_power _) (fun t => ?_) r
  simpa only [bridge_const _ _ _ _ hc, Pi.mul_apply] using charge_pair hJ hn hq hg n t

theorem bridge_zero (J : V → V → ℝ) (p : V → ℝ) (f : (V → ℝ) → ℝ) (r : V → ℝ) :
    bridge J p 0 f r = 0 := by
  simp only [bridge, Pi.zero_apply, zero_mul, Mark.path_zero, mul_zero, Finset.sum_const_zero]

variable [DecidableEq ι] {p : ι → V → ℝ} {k : ι → Fin (2 : ℕ+)}

omit [Fintype V] [DecidableEq V] in
private theorem toggle {s : Finset ι} {j : ι} (hj : j ∈ s) (hk : k j = 1) :
    ((s.erase j).filter fun i => k i = 1).card + 1 =
      (s.filter fun i => k i = 1).card := by
  rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hj,hk⟩)]

theorem hit (hJ : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (he : ∀ i, h i 1 = b i)
    (hg : ∀ i a, |h i a| ≤ g i 0) (hv : ∀ t, Predict.vacuum J h t ≤ Predict.vacuum J g t)
    (hp : ∀ j x, |p j x| ≤ q x) (s : Finset ι)
    (ho : _root_.Odd (s.filter fun i => k i = 1).card) (r : V → ℝ) :
    |moment J h k p s r| ≤ s.card * bridge J q b (power J g q (s.card - 1)) r := by
  have hg' (i : V) : 0 ≤ g i 0 := (abs_nonneg _).trans (hg i 0)
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    obtain ⟨m, hm⟩ := ho
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s.filter fun i => k i = 1).card by omega)
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hj
    let t := s.erase j
    have hsub : t ⊂ s := Finset.erase_ssubset hs
    have ht : j ∉ t := Finset.notMem_erase j s
    have hcard : (t.filter fun i => k i = 1).card + 1 = _ := toggle hs hk
    have hst : s = insert j t := (Finset.insert_erase hs).symm
    rw [hst, extract hJ k p ht, Finset.card_insert_of_notMem ht, Nat.add_sub_cancel,
      Nat.cast_succ, add_comm _ (1 : ℝ), add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine bridge_abs_le hn (hp j) (fun x => ?_) (continuous_moment _ _ _)
        (continuous_power _) (majorize hJ hn hg hv hp k t) r
      rw [hk, he x, abs_of_nonneg (hb x)]
    refine sum_abs_bound t fun i hi => ?_
    by_cases hi' : k i = 1
    · have hct := toggle hi hi'
      have hodd : _root_.Odd ((t.erase i).filter fun l => k l = 1).card :=
        ⟨m-1, by omega⟩
      have hi'' := ih (t.erase i)
        (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset i t) hsub) hodd
      refine (bridge_abs_le hn (hp j) (abs_partner k hp (k j) i)
        (continuous_moment _ _ _) (continuous_const.mul (continuous_bridge _ _ _ (continuous_power _)))
        hi'' r).trans ?_
      have hh := exchange hJ hn hq hb hg' (t.erase i).card r
      rwa [Finset.card_erase_add_one hi] at hh
    · have he0 : partner k p (k j) i = 0 := by
        funext x
        exact ite_eq_right (show k i ≠ k j from fun h => hi' (h.trans hk))
      rw [he0, bridge_zero, abs_zero]
      exact bridge_nonneg hn hq hb (power_nonneg hJ hn hq hg' _) r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end

/-!
# An odd word is controlled by a single transverse response

Every unmarked leg can be paid for in the aligned graph. At the
last step a positive test field bounds all remaining powers, and
decreasing that field only increases the transverse kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace


open Positive.Plane (matrix field matrix_nonneg matrix_symm)
open Stiffness.Slab (kernel)

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι]
    (x y : E → V) {L : E → ℝ} {a b q : V → ℝ}
    {k : ι → Fin (2 : ℕ+)} {p : ι → V → ℝ}

private theorem aligned (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (n : ℕ) :
    bridge (matrix x y L) q b (power (matrix x y L) (field a 0) q n) 1 ≤
      (2 * n.factorial : ℝ) * (Positive.Plane.Z x y L (a+q) 0 *
        ∑ i, q i * ∑ j, b j * kernel (N := 2) 0 1 x y L a i j) := by
  let J := matrix x y L
  let t := Predict.vacuum J (field (a+q) 0)
  let c : ℝ := 2 * n.factorial
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : Continuous t := Predict.continuous_vacuum
  have hm := bridge_mono (J := J) (f := power J (field a 0) q n)
    (g := fun r => c * t r) (matrix_nonneg x y hL) hq hb (continuous_power _)
    (continuous_const.mul hc') (growth x y hL ha hq n) 1
  rw [bridge_const J q b c hc'] at hm
  refine hm.trans ?_
  change c * bridge J q b t 1 ≤ _
  unfold t J
  rw [bridge_vacuum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (Positive.Plane.Z_pos _ _ _ _ _).le) hc
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hb j)) (hq i)
  exact Slab.kernel_anti (N := 2) (i := 0) (j := 1) (by decide) (by decide) (by decide)
    hL ha (le_add_of_nonneg_right hq) i j

theorem mean_bound (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hp : ∀ j i, |p j i| ≤ q i) (s : Finset ι)
    (ho : _root_.Odd (s.filter fun i => k i = 1).card) :
    Positive.Plane.Z x y L a b *
      |LeeYang.mean (Positive.Plane.action x y L a b)
        (fun σ => word k p s (fun i => (σ i).val))| ≤
      (s.card : ℝ) * (2 * ((s.card-1).factorial : ℝ) *
        (Positive.Plane.Z x y L (a+b+q) 0 *
          ∑ i, q i * ∑ j, b j * kernel (N := 2) 0 1 x y L (a+b) i j)) := by
  have hh := hit (k := k) (matrix_symm x y L) (matrix_nonneg x y hL)
    hq hb (axis_one a b) (axis_bound ha hb) (joint_le x y hL ha hb) hp s ho 1
  rw [moment, Predict.shell_one, Positive.Plane.vacuum_one, Positive.Plane.energy,
    abs_mul, abs_of_pos (Positive.Plane.Z_pos ..)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (aligned x y hL (add_nonneg ha hb) hb hq _) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
