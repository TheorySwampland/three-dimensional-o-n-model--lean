module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Hankel

/-! A normalized inward orbit has a finite set of slow modes.
A first difference cancels the requested endpoint. The remaining
factors remove only strictly contracting geometric modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence

open Filter
open scoped Topology InnerProductSpace

open Stress QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Multiple.Expansion (Modes Index modes orthogonal_decay)
open Correlation (tick tick_unit tick_add tick_weight)
open Reheat.Reconstruction.Moment (weight_pow)
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J e d a : ℝ} {x y : Space G Δ}
    {u : ℕ → Space G Δ} {r : List ℝ}
    {b : Modes G Δ J} {i : Index G Δ J}

def Orbit (e : ℝ) (u : ℕ → Space G Δ) :=
  ∀ n k, u (n+k) = ((2:ℝ)^e)^n • flow G Δ (tick n) (u k)

def orbit (e : ℝ) (x : Space G Δ) (n : ℕ) :=
  ((2:ℝ)^e)^n • flow G Δ (tick n) x

theorem radial (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (e : ℝ) (x : Space G Δ) : Orbit e (orbit e x) := by
  intro n k
  unfold orbit
  rw [tick_add,pow_add,map_smul,flow_mul hc hb (tick_unit n) (tick_unit k),mul_smul]

theorem Orbit.step (h : Orbit e u) (a : ℝ) : Orbit e (step a u) := by
  intro n k
  simp only [Recurrence.step,add_assoc,h n,map_sub,map_smul,smul_sub]
  rw [smul_comm a]

theorem Orbit.apply (h : Orbit e u) (r : List ℝ) : Orbit e (apply r u) := by
  induction r generalizing u with
  | nil => exact h
  | cons a r ih => exact ih (h.step a)

theorem read (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : Orbit e u) (b : Modes G Δ J) (i : Index G Δ J) (k : ℕ) :
    ⟪(b.basis i).val,u (1+k)⟫_ℝ =
      (2:ℝ)^(e-b.degree i) * ⟪(b.basis i).val,u k⟫_ℝ := by
  rw [h 1 k,real_inner_smul_right,← flow_symm hc hb (tick_unit 1),b.law i _ (tick_unit 1),
    real_inner_smul_left,tick_weight,weight_pow,pow_one,pow_one,← mul_assoc,
    ← Real.rpow_add zero_lt_two,sub_eq_add_neg]

theorem apply_zero (h : ∀ n, ⟪x,u n⟫_ℝ = 0) (r : List ℝ) (k : ℕ) :
    ⟪x,apply r u k⟫_ℝ = 0 := by
  induction r generalizing u with
  | nil => exact h k
  | cons a r ih =>
    exact ih (u := step a u) (fun n => by rw [step,inner_sub_right,
      real_inner_smul_right,h,h,mul_zero,sub_zero])

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb

theorem cancel (h : Orbit e u) (hi : (2:ℝ)^(e-b.degree i) ∈ r) (k : ℕ) :
    ⟪(b.basis i).val,apply r u k⟫_ℝ = 0 := by
  induction r generalizing u with
  | nil => simp at hi
  | cons a r ih =>
    rcases List.mem_cons.mp hi with ha|ha
    · refine apply_zero (u := step a u) (fun n => ?_) r k
      rw [step,inner_sub_right,real_inner_smul_right,add_comm n,read hc hb h,ha,sub_self]
    · exact ih (h.step a) ha

theorem below (h : Orbit e u) (hd : b.degree i < e)
    (hx : ∀ d < e, u 0 ∈ (Band G Δ d)ᗮ) (k : ℕ) :
    ⟪(b.basis i).val,u k⟫_ℝ = 0 := by
  have hz : ⟪(b.basis i).val,u 0⟫_ℝ = 0 := hx _ hd _
    (show Eigen G Δ (b.degree i) (b.basis i).val from b.law i).band
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [add_comm k,read hc hb h,ih,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence
end
