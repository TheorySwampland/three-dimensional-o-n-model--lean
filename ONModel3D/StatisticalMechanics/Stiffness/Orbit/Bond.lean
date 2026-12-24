module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Smooth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.WardVariation
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Local rotations of the spins as a one-parameter group, and weighted sums over
bonds along its orbits. The slopes are sums of the same kind, with one more
factor of the angle difference of the bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open PhaseDiagram (LatticeBond continuous_spin)
open PhaseDiagram.Infrared (Generator flow flow_apply flow_zero continuous_flow hasDerivAt_flow
  difference)
open scoped InnerProductSpace

variable {N : ℕ+}


/-- The rotations by the angles `t a(x)` as a one-parameter group. -/
def rotation (B : Generator N) (a : Site →₀ ℝ) : Turn (SpinConfiguration N) where
  move := flow B a
  continuous_move := continuous_flow B a
  move_zero := flow_zero B a
  move_add s t σ := by
    funext x
    refine Subtype.ext ?_
    rw [flow_apply, flow_apply, flow_apply, add_comm s t, add_mul, B.rotation_add_apply]

/-- Products of the two spins of a bond and of their images under the generator. -/
def bondRead (B : Generator N) : ℕ → LatticeBond → SpinConfiguration N → ℝ
  | 0, e, σ => ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ
  | 1, e, σ => ⟪(σ e.1).val, B.op (σ (target e)).val⟫_ℝ
  | 2, e, σ => ⟪B.op (σ e.1).val, B.op (σ (target e)).val⟫_ℝ
  | _, e, σ => ⟪B.op (σ e.1).val, B.op (B.op (σ (target e)).val)⟫_ℝ

/-- A weighted sum over finitely many bonds. -/
def bondTotal (B : Generator N) (k : ℕ) (I : Finset LatticeBond) (c : LatticeBond → ℝ)
    (σ : SpinConfiguration N) : ℝ := ∑ e ∈ I, c e * bondRead B k e σ

variable {B : Generator N} {a : Site →₀ ℝ} {I : Finset LatticeBond} {c d : LatticeBond → ℝ}

theorem continuous_bondRead (B : Generator N) (k : ℕ) (e : LatticeBond) :
    Continuous (bondRead B k e) := by
  have h (x : Site) := continuous_spin N x
  have h1 (x : Site) : Continuous fun σ : SpinConfiguration N => B.op (σ x).val :=
    B.op.continuous.comp (h x)
  match k with
  | 0 => exact (h _).inner (h _)
  | 1 => exact (h _).inner (h1 _)
  | 2 => exact (h1 _).inner (h1 _)
  | _ + 3 => exact (h1 _).inner (B.op.continuous.comp (h1 _))

theorem continuous_bondTotal (B : Generator N) (k : ℕ) (I : Finset LatticeBond)
    (c : LatticeBond → ℝ) : Continuous (bondTotal B k I c) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_bondRead B k e)

/-- The sign in the slope of a bond product. -/
def slopeSign (k : ℕ) : ℝ := if k = 1 then 1 else -1

theorem hasDerivAt_bondRead {k : ℕ} (hk : k < 3) (e : LatticeBond) (t : ℝ)
    (σ : SpinConfiguration N) : HasDerivAt (fun r => bondRead B k e (flow B a r σ))
      (slopeSign k * difference a e * bondRead B (k + 1) e (flow B a t σ)) t := by
  have h (x : Site) := hasDerivAt_flow B a t σ x
  have h1 (x : Site) : HasDerivAt (fun r => B.op (flow B a r σ x).val)
      (a x • B.op (B.op (flow B a t σ x).val)) t := by
    simpa only [Function.comp_def, map_smul] using B.op.hasFDerivAt.comp_hasDerivAt t (h x)
  interval_cases k
  · refine (HasDerivAt.inner ℝ (h e.1) (h (target e))).congr_deriv ?_
    simp only [slopeSign, bondRead, difference, real_inner_smul_right, real_inner_smul_left, B.skew]
    norm_num
    ring
  · refine (HasDerivAt.inner ℝ (h e.1) (h1 (target e))).congr_deriv ?_
    have h2 := B.skew (flow B a t σ e.1).val (B.op (flow B a t σ (target e)).val)
    simp only [slopeSign, bondRead, difference, real_inner_smul_right, real_inner_smul_left,
      ite_true]
    linear_combination a (target e) * h2
  · refine (HasDerivAt.inner ℝ (h1 e.1) (h1 (target e))).congr_deriv ?_
    simp only [slopeSign, bondRead, difference, real_inner_smul_right, real_inner_smul_left]
    rw [B.skew (B.op _)]
    norm_num
    ring

theorem hasSlope_bondTotal {k : ℕ} (hk : k < 3) (I : Finset LatticeBond) (c : LatticeBond → ℝ) :
    (rotation B a).HasSlope (bondTotal B k I c)
      (bondTotal B (k + 1) I fun e => slopeSign k * (c e * difference a e)) := by
  refine ⟨continuous_bondTotal B k I c, continuous_bondTotal B _ I _, fun t σ => ?_⟩
  refine (HasDerivAt.fun_sum fun e _ =>
    (hasDerivAt_bondRead (a := a) hk e t σ).const_mul (c e)).congr_deriv ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  change _ = slopeSign k * (c e * difference a e) * bondRead B (k + 1) e (flow B a t σ)
  ring

/-- A common bound of all bond products. -/
def bondBound (B : Generator N) : ℝ := (1 + ‖B.op‖) ^ 3

theorem bondBound_pos (B : Generator N) : 0 < bondBound B := by unfold bondBound; positivity

theorem abs_bondRead_le (k : ℕ) (e : LatticeBond) (σ : SpinConfiguration N) :
    |bondRead B k e σ| ≤ bondBound B := by
  set b := ‖B.op‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have h (x : Site) : ‖(σ x).val‖ = 1 := norm_eq_of_mem_sphere (σ x)
  have h1 (x : Site) : ‖B.op (σ x).val‖ ≤ b := by
    simpa [h x] using B.op.le_opNorm (σ x).val
  have h2 (x : Site) : ‖B.op (B.op (σ x).val)‖ ≤ b * b :=
    (B.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h1 x) hb0)
  have hu (u v : SpinSpace N) : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have p1 : 1 ≤ bondBound B := one_le_pow₀ (by linarith)
  have p2 : b ≤ bondBound B := by unfold bondBound; nlinarith [mul_nonneg hb0 hb0, pow_nonneg hb0 3]
  have p3 : b * b ≤ bondBound B := by unfold bondBound; nlinarith [pow_nonneg hb0 3]
  have p4 : b * (b * b) ≤ bondBound B := by unfold bondBound; nlinarith [mul_nonneg hb0 hb0]
  match k with
  | 0 => exact (hu _ _).trans (by rw [h, h, one_mul]; exact p1)
  | 1 => exact (hu _ _).trans (by rw [h, one_mul]; exact (h1 _).trans p2)
  | 2 => exact (hu _ _).trans ((mul_le_mul (h1 _) (h1 _) (norm_nonneg _) hb0).trans p3)
  | _ + 3 => exact (hu _ _).trans ((mul_le_mul (h1 _) (h2 _) (norm_nonneg _) hb0).trans p4)

theorem abs_bondTotal_le (k : ℕ) (I : Finset LatticeBond) (c : LatticeBond → ℝ)
    (σ : SpinConfiguration N) : |bondTotal B k I c σ| ≤ bondBound B * ∑ e ∈ I, |c e| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_bondRead_le k e σ) (abs_nonneg _)

theorem bondTotal_add (k : ℕ) (σ : SpinConfiguration N) :
    bondTotal B k I (fun e => c e + d e) σ = bondTotal B k I c σ + bondTotal B k I d σ := by
  simp only [bondTotal, add_mul, Finset.sum_add_distrib]

theorem bondTotal_const_mul (k : ℕ) (s : ℝ) (σ : SpinConfiguration N) :
    bondTotal B k I (fun e => s * c e) σ = s * bondTotal B k I c σ := by
  simp only [bondTotal, Finset.mul_sum, mul_assoc]

/-- The set of bonds may be enlarged by bonds without weight. -/
theorem bondTotal_subset {J : Finset LatticeBond} (h : I ⊆ J) (hc : ∀ e ∈ J, e ∉ I → c e = 0)
    (k : ℕ) (σ : SpinConfiguration N) : bondTotal B k I c σ = bondTotal B k J c σ :=
  Finset.sum_subset h fun e he hi => by rw [hc e he hi, zero_mul]

theorem bondTotal_congr (h : ∀ e ∈ I, c e = d e) (k : ℕ) (σ : SpinConfiguration N) :
    bondTotal B k I c σ = bondTotal B k I d σ :=
  Finset.sum_congr rfl fun e he => by rw [h e he]

/-- A bond without an angle difference keeps its products along the orbit. -/
theorem bondRead_zero_move (e : LatticeBond) (h : a e.1 = 0) (h' : a (target e) = 0) (t : ℝ)
    (σ : SpinConfiguration N) : bondRead B 0 e (flow B a t σ) = bondRead B 0 e σ := by
  simp only [bondRead, flow_apply, h, h', mul_zero, B.rotation_zero_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
