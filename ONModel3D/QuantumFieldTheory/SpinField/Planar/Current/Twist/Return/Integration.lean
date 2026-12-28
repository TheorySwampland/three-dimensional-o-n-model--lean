module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Operator

/-! Cancel the jumps to the field vertex, integrate along the marked
coordinate, then extend the identity to the faces of the radius cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open NonGaussian.Bridge Sector
open Rotor (extend extend_nonneg extend_one extend_mono continuous_extend)
open Transfer (Reading)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

open Filter
open Current.Field.Trail (Weight Radius cut cut_apply hold hold_cut)
open scoped Topology

variable [DecidableEq V]

def witness (i : V) (A : V → ℤ) (x : V) : Reading V :=
  ⟨fun q => difference R.graph none (some i) (complete A) (some x) (extend q),
    (continuous_difference _ _ _ _ _).comp continuous_extend⟩

def density (i : V) (A : V → ℤ) (x : V) : Reading V :=
  (if x = i then unnormalized R A ^ 2 else 0) +
    ∑ y, R.base.jump x y • (witness R i A y + witness R i (A + unit x - unit y) y)

theorem witness_deriv (i : V) (A : V → ℤ) (x : V) {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => witness R i A x (Function.update q x t))
      (density R i A x q) (q x) := by
  have hu : ∀ y, 0 < extend q y := by rintro (_|y); exact zero_lt_one; exact hq y
  have hd := difference_deriv R.graph none (some i) (complete A) (some x) (by simp) hu
  rw [R.jump_split] at hd
  simp only [← Rotor.extend_update, Rotor.extend_some, difference_ghost,
    add_zero,mul_zero,zero_add,Option.some.injEq] at hd
  refine hd.congr_deriv ?_
  simp only [density,ContinuousMap.add_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,witness,ContinuousMap.coe_mk,complete_shift]
  split <;> rfl

omit [Fintype V] in
private theorem integrate_positive (F G : Reading V) (x : V)
    (h0 : ∀ q, F (Function.update q x 0) = 0)
    (hD : ∀ q : V → ℝ, (∀ y, 0 < q y) →
      HasDerivAt (fun t => F (Function.update q x t)) (G q) (q x))
    {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    F q = Transfer.hold x G q := by
  let w (t : ℝ) := F (Function.update q x t)
  let f (t : ℝ) := G (Function.update q x t)
  have hw : Continuous w := F.continuous.comp (continuous_section _ _)
  have hf : Continuous f := G.continuous.comp (continuous_section _ _)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 (q x)) : HasDerivAt w (f t) t := by
    have hp (y) : 0 < Function.update q x t y := by
      by_cases hy : y = x
      · simpa [hy] using ht.1
      · rw [Function.update_of_ne hy]
        exact hq y
    simpa only [Function.update_self,Function.update_idem] using hD _ hp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hq x).le hw.continuousOn hd
    (hf.intervalIntegrable 0 (q x))
  have hz : w 0 = 0 := h0 q
  rw [hz,sub_zero] at h
  refine Eq.trans ?_ h.symm
  simp [w]

omit [Fintype V] in
theorem integrate_at (F G : Reading V) (x : V)
    (h0 : ∀ q, F (Function.update q x 0) = 0)
    (hD : ∀ q : V → ℝ, (∀ y, 0 < q y) →
      HasDerivAt (fun t => F (Function.update q x t)) (G q) (q x))
    {q : V → ℝ} (hq : 0 ≤ q) :
    F q = Transfer.hold x G q := by
  let p (t : ℝ) (y : V) := q y + t
  have hp : Tendsto p (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous p := continuous_pi fun _ => continuous_const.add continuous_id
    have hz : p 0 = q := funext fun y => add_zero _
    rw [← hz]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    ((F.continuous.tendsto _).comp hp)
    (((Transfer.hold x G).continuous.tendsto _).comp hp) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integrate_positive F G x h0 hD (q := p t) (fun y => add_pos_of_nonneg_of_pos (hq y) ht)

def diagonal (A : V → ℤ) : Family V := fun Q => cut (unnormalized R (A + Q) ^ 2)

def candidate (i : V) (A : V → ℤ) : Table V := fun x Q => cut (witness R i (A + Q) x)

theorem equation (i : V) (A : V → ℤ) :
    candidate R i A = source i (diagonal R A) + move R (candidate R i A) := by
  funext x Q
  have hw : cut (witness R i (A + Q) x) = hold x (cut (density R i (A + Q) x)) := by
    rw [hold_cut]
    ext q
    exact integrate_at _ _ x (fun _ => by simp [witness,difference,pair,base])
      (fun _ h => witness_deriv R i (A + Q) x h) q.property.1
  simp only [Pi.add_apply,source_apply,move_apply,candidate,diagonal]
  rw [hw,density]
  simp only [map_add,map_sum,map_smul,← add_sub_assoc,← add_assoc]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
