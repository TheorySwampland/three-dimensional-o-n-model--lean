module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Expansion

/-! In the physical graph the field vertex has fixed radius.
A jump to it ends the path, with one terminal for each physical layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open NonGaussian.Bridge Sector
open Rotor (extend extend_nonneg extend_one extend_mono continuous_extend)
open Transfer (Reading)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

open Filter
open Current.Field.Trail (Weight Radius cut cut_apply hold hold_cut full)
open scoped Topology

variable [DecidableEq V]

def signal (i : V) (A B : V → ℤ) (x : V) : Reading V :=
  ⟨fun q => weighted R.graph none (some i) (complete A) (complete B) (some x) (extend q),
    (continuous_weighted _ _ _ _ _ _).comp continuous_extend⟩

def label (A B : V → ℤ) : Reading V := ⟨_,continuous_power A B⟩

/-- The open terminal after a path from the observation site hits the field. -/
def packet (i : V) (A B : V → ℤ) : Reading V :=
  label A B * (⟨fun q => Real.sqrt (q i),(continuous_apply i).sqrt⟩ : Reading V) *
    (unnormalized R (A-unit i) * unnormalized R B -
      unnormalized R A * unnormalized R (B-unit i))

theorem packet_nonneg (i : V) (A B : V → ℤ) (h : B ≤ A) (q : V → ℝ) :
    0 ≤ packet R i A B q := by
  have hp : 0 ≤ label A B q := XY.Current.ratePower_nonneg (fun _ => Real.sqrt_nonneg _) _
  have hu := cross_partition R A B h i q
  rw [mul_comm (unnormalized R (B-unit i) q)] at hu
  exact mul_nonneg (mul_nonneg hp (Real.sqrt_nonneg _)) (sub_nonneg.mpr hu)

omit [DecidableEq V] in
theorem power_extend (A B : V → ℤ) (q : V → ℝ) :
    power (complete A) (complete B) (extend q) = label A B q := by
  rw [power,XY.Current.ratePower,Fintype.prod_option]
  simp only [Function.comp_apply,Rotor.extend_none,Real.sqrt_one,one_pow,one_mul]
  rfl

theorem ghost (i : V) (A B : V → ℤ) (q : V → ℝ) :
    weighted R.graph none (some i) (complete A) (complete B) none (extend q) =
      packet R i A B q := by
  rw [weighted,power_extend,raw,pair,pair,add_sub_cancel_right,base,Rotor.extend_none,
    Real.sqrt_one,one_mul,show complete A + unit none - unit (some i) = complete (A-unit i) by
      rw [complete_sub]; abel,← complete_sub]
  simp only [packet,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
    unnormalized,Rotor.extend_some]
  ring

def flux (i : V) (A B : V → ℤ) (x : V) : Reading V :=
  (if x = i then label A B * (unnormalized R A * unnormalized R B) else 0) +
    ((R.f x / 2) • (packet R i A B + packet R i (A+unit x) (B+unit x)) +
    ∑ y, R.base.jump x y • (signal R i A B y +
      signal R i (A + unit x - unit y) (B + unit x - unit y) y))

theorem signal_deriv (i : V) (A B : V → ℤ) (h : B ≤ A) (x : V)
    {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => signal R i A B x (Function.update q x t))
      (flux R i A B x q) (q x) := by
  have hu : ∀ y, 0 < extend q y := by rintro (_|y); exact zero_lt_one; exact hq y
  have hd := weighted_deriv R.graph none (some i) (complete A) (complete B)
    (some x) (by simp) (h x) hu
  rw [R.jump_split,ghost,← complete_add,← complete_add,ghost,power_extend] at hd
  simp only [← Rotor.extend_update,Rotor.extend_some,Option.some.injEq] at hd
  refine hd.congr_deriv ?_
  simp only [flux,ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,signal,ContinuousMap.coe_mk,complete_shift]
  split <;> rfl

/-! The initial value problem on the whole physical radius cube.
A root closure and a jump to the field give distinct terminal weights. -/

def live (i : V) (A B : V → ℤ) : Table V :=
  fun x Q => cut (signal R i (A+Q) (B+Q) x)

/-- The last jump is assigned to either physical layer. -/
def terminal (i : V) (A B : V → ℤ) (x : V) : Family V := fun Q =>
  cut (packet R i (A+Q) (B+Q) + packet R i (A+Q+unit x) (B+Q+unit x))

def stock (i : V) (A B : V → ℤ) : Table V :=
  fun x Q => (R.f x / 2) • hold x (terminal R i A B x Q)

theorem stock_eq (i : V) (A B : V → ℤ) :
    stock R i A B = ∑ x, (R.f x / 2) • source x (terminal R i A B x) := by
  funext x Q
  simp [stock,Finset.sum_apply,Pi.smul_apply,source_apply,smul_ite]

omit [DecidableEq V] in
theorem closure (A B Q : V → ℤ) :
    cut (label (A+Q) (B+Q) * (unnormalized R (A+Q) * unnormalized R (B+Q))) =
      joint R A B Q := by
  ext q
  change power (A+Q) (B+Q) q.val * _ = _
  rw [power_shift]
  rfl

theorem equation (i : V) (A B : V → ℤ) (h : B ≤ A) :
    live R i A B = source i (joint R A B) + (stock R i A B + move R (live R i A B)) := by
  funext x Q
  have hw : cut (signal R i (A+Q) (B+Q) x) = hold x (cut (flux R i (A+Q) (B+Q) x)) := by
    rw [hold_cut]
    ext q
    exact integrate_at _ _ x (fun _ => by simp [signal,weighted,raw,pair,base])
      (fun _ hq => signal_deriv R i (A+Q) (B+Q) (add_le_add h le_rfl) x hq) q.property.1
  simp only [Pi.add_apply,source_apply,stock,move_apply,live,terminal]
  rw [hw,flux]
  simp only [map_add,map_sum,map_smul,← add_sub_assoc,← add_assoc]
  split <;> simp [closure]

theorem live_bound (i : V) (A B : V → ℤ) (x : V) (Q : V → ℤ) (q : Radius V) :
    |live R i A B x Q q| ≤ 2 * vacuum R.graph 1 ^ 2 := by
  have hu : extend q.val ≤ 1 := (extend_mono q.property.2).trans_eq extend_one
  change |weighted R.graph none (some i) (complete (A+Q)) (complete (B+Q)) (some x)
    (extend q.val)| ≤ _
  rw [weighted,abs_mul,power_extend]
  have he : |label (A+Q) (B+Q) q.val| ≤ 1 := by
    change |remaining (A+Q) (B+Q) q| ≤ 1
    rw [abs_of_nonneg (remaining_nonneg _ _ _)]
    exact remaining_le _ _ _
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
  rw [raw,two_mul]
  exact (abs_sub _ _).trans (add_le_add (pair_bound _ _ _ _ _ hu) (pair_bound _ _ _ _ _ hu))

theorem live_root (i : V) (A B : V → ℤ) :
    live R i A B i 0 full =
      unnormalized R A 1 * unnormalized R B 1 -
        unnormalized R (A+unit i) 1 * unnormalized R (B-unit i) 1 := by
  change weighted R.graph none (some i) (complete (A+0)) (complete (B+0))
    (some i) (extend 1) = _
  have he : label A B 1 = 1 := by simp [label,power,XY.Current.ratePower]
  rw [add_zero,add_zero,weighted,power_extend,he,one_mul,raw,pair,pair,add_sub_cancel_right,
    ← complete_add,← complete_sub,base,Rotor.extend_some,Pi.one_apply,Real.sqrt_one,
    one_mul,one_mul,one_mul]
  rfl

/-! A finite number of jumps leaves the same factorial tail as on
the diagonal. The infinite expansion separates closed returns from
terminations at the field without subtracting any positive weights. -/

theorem terminal_nonneg (i : V) (A B : V → ℤ) (h : B ≤ A) (x : V) :
    0 ≤ terminal R i A B x :=
  fun _ q => add_nonneg (packet_nonneg _ _ _ _ (add_le_add h le_rfl) q.val)
    (packet_nonneg _ _ _ _ (add_le_add (add_le_add h le_rfl) le_rfl) q.val)

/-- Contribution of paths reaching a field edge after exactly `n`
ordinary edges. Neither endpoint at the field is subsequently paired. -/
def exit (i : V) (A B : V → ℤ) (n : ℕ) :=
  ∑ x, R.f x / 2 * term R x n i 0 full (terminal R i A B x)

theorem exit_nonneg (i : V) (A B : V → ℤ) (h : B ≤ A) (n : ℕ) : 0 ≤ exit R i A B n :=
  Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (R.field x) zero_le_two)
    (term_nonneg _ _ _ _ _ _ (terminal_nonneg R i A B h x))

theorem exit_eq (i : V) (A B : V → ℤ) (n : ℕ) :
    exit R i A B n = (move R ^ n) (stock R i A B) i 0 full := by
  rw [stock_eq,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  rfl

theorem combined (i : V) (A B : V → ℤ) (h : B ≤ A) :
    HasSum (fun n => term R i n i 0 full (joint R A B) + exit R i A B n)
      (live R i A B i 0 full) := by
  have he := equation R i A B h
  rw [← add_assoc] at he
  have hd := eq_sub_of_add_eq he.symm
  let T := live R i A B
  have hu (n : ℕ) : term R i n i 0 full (joint R A B) + exit R i A B n =
      (move R ^ n) T i 0 full - (move R ^ (n+1)) T i 0 full := by
    rw [exit_eq]
    have hv := congrArg (fun K : Table V => (move R ^ n) K i 0 full) hd
    rw [map_add,map_sub] at hv
    rw [pow_succ]
    exact hv
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    add_nonneg (term_nonneg R i n i 0 full (joint_nonneg R A B)) (exit_nonneg R i A B h n))]
  simp only [hu,Finset.sum_range_sub']
  simpa only [sub_zero] using! (power_zero R (by positivity) (live_bound R i A B)
    i 0 full).const_sub (T i 0 full)

theorem exit_sum (i : V) (A B : V → ℤ) (h : B ≤ A) :
    HasSum (exit R i A B)
      (live R i A B i 0 full - lift R i (joint R A B) i 0 full) := by
  have he := (combined R i A B h).sub (joint_summable R i A B i 0 full).hasSum
  exact he.congr_fun fun _ => (add_sub_cancel_left _ _).symm

/-! Exact decomposition of a marked location into a return before
seeing the field, a field-to-field path, and an open branch. -/

def mass (i : V) (A B : V → ℤ) :=
  (∑' n, exit R i A B n) / (unnormalized R A 1 * unnormalized R B 1)

theorem mass_nonneg (i : V) (A B : V → ℤ) (h : B ≤ A) : 0 ≤ mass R i A B :=
  div_nonneg (tsum_nonneg (exit_nonneg R i A B h))
    (mul_nonneg (unnormalized_nonneg _ _ _) (unnormalized_nonneg _ _ _))

theorem mass_eq (i : V) (A B : V → ℤ) (h : B ≤ A)
    (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    mass R i A B = 1 - loop R i A B - upper R A i * lower R B i := by
  have hp := R.Z_pos 1
  rw [mass,(exit_sum R i A B h).tsum_eq,live_root,loop,upper,lower]
  simp only [unnormalized_one]
  field_simp
  ring

theorem conservation (i : V) (A B : V → ℤ) (h : B ≤ A)
    (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    loop R i A B + upper R A i * lower R B i + mass R i A B = 1 := by
  rw [mass_eq R i A B h hA hB]
  ring

theorem crossing (P : V → ℤ) (hp : 0 ≤ P) (i : V)
    (hv : 0 < R.read (mark (P + unit i))) (hw : 0 < R.read (mark (-P + unit i))) :
    let A := P + unit i
    let B := -P + unit i
    let U := R.read (mark P)
    let V₁ := R.read (mark A)
    let W := R.read (mark B)
    let H := R.read (mark (P - (unit i + unit i)))
    let N := R.read (mark (P + (unit i + unit i)))
    V₁ / W * U * ((H - N) / 2) ≤ V₁ * W * mass R i A B := by
  intro A B U V₁ W H N
  have h : B ≤ A := add_le_add ((neg_nonpos.mpr hp).trans hp) le_rfl
  rw [mass_eq R i A B h hv hw]
  exact Return.crossing R P i hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening
end
