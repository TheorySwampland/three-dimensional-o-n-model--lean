module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Primitive

/-! Holding one marked path segment at a fixed site contributes the
reciprocal number of possible attachments. Paths of a fixed length
also act continuously on terminal weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica

open Filter StatisticalMechanics Susceptibility.Average
open Current.Field.Trail (Weight Radius Column hold hold_mono hold_nonneg step step_apply step_sum full)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

open NonGaussian.Bridge.Sector (integral_ratePower ratePower_add)
open Current.Field.Trail (cut hold_cut cut_apply)
open PhaseDiagram.XY.Current (ratePower ratePower_single)

def monomial (d : V → ℕ) : Weight V :=
  cut ⟨fun q => ratePower q d,continuous_finsetProd _ fun i _ => (continuous_apply i).pow _⟩

omit [DecidableEq V] in
theorem monomial_apply (d : V → ℕ) (q : Radius V) : monomial d q = ratePower q.val d := rfl

omit [DecidableEq V] in
theorem monomial_nonneg (d : V → ℕ) (q : Radius V) : 0 ≤ monomial d q :=
  Finset.prod_nonneg fun x _ => pow_nonneg (q.property.1 x) _

omit [DecidableEq V] in
theorem monomial_le (d : V → ℕ) (q : Radius V) : monomial d q ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ => pow_nonneg (q.property.1 x) _) fun x _ =>
    pow_le_one₀ (q.property.1 x) (q.property.2 x)

omit [DecidableEq V] in
theorem monomial_full (d : V → ℕ) : monomial d full = 1 := by
  simp [monomial_apply,Current.Field.Trail.full,ratePower]

theorem hold_monomial (d : V → ℕ) (x : V) :
    hold x (monomial d) = (d x + 1 : ℝ)⁻¹ • monomial (d + tag x) := by
  ext q
  rw [monomial,hold_cut]
  change (∫ t in (0:ℝ)..q.val x, ratePower (Function.update q.val x t) d) = _
  rw [integral_ratePower,ContinuousMap.smul_apply,smul_eq_mul,monomial_apply,
    ratePower_add,tag,ratePower_single]
  ring

omit [Fintype V] in
private theorem hold_norm (x : V) (F : Weight V) : ‖hold x F‖ ≤ 1 * ‖F‖ := by
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun q => ?_
  let b : Weight V := ContinuousMap.const _ ‖F‖
  have he : hold x b q ≤ ‖F‖ := by
    change (∫ _t in (0:ℝ)..q.val x, ‖F‖) ≤ _
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (q.property.2 x)
  have hu (r : Radius V) : |F r| ≤ ‖F‖ := by
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm r
  have h1 : F ≤ b := fun r => (le_abs_self _).trans (hu r)
  have h2 : -F ≤ b := fun r => (neg_le_abs _).trans (hu r)
  rw [Real.norm_eq_abs]
  refine abs_le'.mpr ⟨(hold_mono x h1 q).trans he,?_⟩
  have ht : hold x (-F) q ≤ ‖F‖ := (hold_mono x h2 q).trans he
  rwa [map_neg,ContinuousMap.neg_apply] at ht

omit [Fintype V] in
theorem continuous_hold (x : V) : Continuous (hold x) :=
  ((hold x).mkContinuous 1 (hold_norm x)).continuous

private theorem continuous_walk (i : V) (n : ℕ) (x : V) (Q : V → ℤ) :
    Continuous fun F => (move R ^ n) (source i F) x Q := by
  induction n generalizing x Q with
  | zero =>
    change Continuous (fun F => source i F x Q)
    by_cases hx : x = i
    · simp only [source_apply,ite_eq_left hx]
      exact (continuous_hold x).comp (continuous_apply Q)
    · simp only [source_apply,ite_eq_right hx]
      exact continuous_const
  | succ n ih =>
    rw [pow_succ']
    change Continuous fun F => move R ((move R ^ n) (source i F)) x Q
    simp only [move_apply]
    exact continuous_finsetSum _ fun y _ =>
      ((continuous_hold x).comp ((ih y Q).add (ih y (Q + unit x - unit y)))).const_smul
        (R.base.jump x y)

theorem continuous_term (i : V) (n : ℕ) (x : V) (Q : V → ℤ) (q : Radius V) :
    Continuous (term R i n x Q q) :=
  (continuous_eval_const q).comp (continuous_walk R i n x Q)

theorem term_sum {I : Type} {F : I → Family V} {G : Family V} (h : HasSum F G)
    (i : V) (n : ℕ) (x : V) (Q : V → ℤ) (q : Radius V) :
    HasSum (fun z => term R i n x Q q (F z)) (term R i n x Q q G) :=
  h.map _ (continuous_term R i n x Q q)

/-! The holding operators commute, so a fixed terminal monomial can
be integrated in the order in which the path visits the sites.
Each factor records the degree before adding the next segment. -/

open Current.Field.Trail (hold_comm)

def record (c : (V → ℤ) → ℝ) (d : V → ℕ) : Family V :=
  fun Q => c Q • monomial d

def walk (i : V) (c : (V → ℤ) → ℝ) : ℕ → V → (V → ℤ) → (V → ℕ) → ℝ
  | 0, x, Q, d => if x = i then (d x + 1 : ℝ)⁻¹ * c Q else 0
  | k+1, x, Q, d => (d x + 1 : ℝ)⁻¹ * ∑ y, R.base.jump x y *
      (walk i c k y Q (d + tag x) + walk i c k y (Q + unit x - unit y) (d + tag x))

/-- The Boolean records which physical layer pays for the edge. -/
def transfer (a : PhaseDiagram.XY.Current.Arrow E) (b : Bool) (Q : V → ℤ) :=
  if b then Q else Q + unit (R.base.tail a) - unit (R.base.head a)

theorem walk_succ (i : V) (c : (V → ℤ) → ℝ) (k : ℕ) (x : V)
    (Q : V → ℤ) (d : V → ℕ) :
    walk R i c (k+1) x Q d =
      (d x + 1 : ℝ)⁻¹ * ∑ a : PhaseDiagram.XY.Current.Arrow E with R.base.tail a = x,
        R.J a.1 / 2 * ∑ b : Bool,
          walk R i c k (R.base.head a) (transfer R a b Q) (d + tag x) := by
  rw [walk,NonGaussian.Bridge.Sector.jump_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a ha => ?_)
  rw [Fintype.sum_bool]
  simp only [transfer,ite_true,Bool.false_eq_true,ite_false,(Finset.mem_filter.mp ha).2]
  rfl

theorem through (z i : V) (k : ℕ) (x : V) (Q : V → ℤ) (F : Family V) :
    hold z ((move R ^ k) (source i F) x Q) =
      (move R ^ k) (source i (fun A => hold z (F A))) x Q := by
  induction k generalizing x Q with
  | zero =>
    change hold z (source i F x Q) = source i (fun A => hold z (F A)) x Q
    rw [source_apply,source_apply]
    split
    · exact hold_comm z x _
    · exact map_zero _
  | succ k ih =>
    rw [pow_succ']
    let U := (move R ^ k) (source i F)
    let W := (move R ^ k) (source i (fun A => hold z (F A)))
    change hold z (move R U x Q) = move R W x Q
    rw [move_apply,move_apply,map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul,hold_comm z x,map_add]
    rw [show hold z (U y Q) = W y Q from ih _ _,
      show hold z (U y (Q + unit x - unit y)) = W y (Q + unit x - unit y) from ih _ _]

theorem through_record (z i : V) (k : ℕ) (x : V) (Q : V → ℤ)
    (c : (V → ℤ) → ℝ) (d : V → ℕ) :
    hold z ((move R ^ k) (source i (record c d)) x Q) full =
      (d z + 1 : ℝ)⁻¹ * term R i k x Q full (record c (d + tag z)) := by
  have he : (fun A => hold z (record c d A)) = (d z + 1 : ℝ)⁻¹ • record c (d + tag z) := by
    funext A
    simp only [record,map_smul,hold_monomial,Pi.smul_apply,smul_comm (c A)]
  rw [through,he,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,ContinuousMap.smul_apply]
  rfl

theorem term_record (i : V) (k : ℕ) (x : V) (Q : V → ℤ) (c : (V → ℤ) → ℝ) (d : V → ℕ) :
    term R i k x Q full (record c d) = walk R i c k x Q d := by
  induction k generalizing x Q d with
  | zero =>
    change source i (record c d) x Q full = _
    rw [walk,source_apply]
    split
    · simp only [record,map_smul,hold_monomial,ContinuousMap.smul_apply,smul_eq_mul,
        monomial_full,mul_one]
      exact mul_comm ..
    · rfl
  | succ k ih =>
    change (move R ^ (k+1)) (source i (record c d)) x Q full = _
    rw [pow_succ']
    change move R ((move R ^ k) (source i (record c d))) x Q full = _
    rw [move_apply,ContinuousMap.sum_apply,walk,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ContinuousMap.smul_apply,smul_eq_mul,map_add,ContinuousMap.add_apply,
      through_record,through_record,ih,ih]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica
end
