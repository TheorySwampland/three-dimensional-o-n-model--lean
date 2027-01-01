module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Local.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Absorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The last interpolation level may follow the sample depth without approaching the outer cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}
open Source.Strong (Placement)
open Source.Cloud (leg)
open StatisticalMechanics
variable {τ : ℝ}
variable {n₀ n₁ : ℕ} {X₁ : ℝ}

def block (n : ℕ) := Icc ((1/2:ℝ)^(80*n+160)) ((1/2:ℝ)^(80*n))

theorem levels (hx : 0 ≤ X₁) (hl : (n₀:ℝ)*log 2 ≤ X₁) :
    ∃ n₁ ≥ n₀, (2:ℝ)^n₁ ≤ exp X₁ ∧ (1/2:ℝ)^(80*n₁+160) ≤ exp (-X₁) := by
  let m := ⌊X₁/log 2⌋₊
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have hm : n₀ ≤ m := Nat.le_floor ((le_div_iff₀ hp).mpr hl)
  have ha : (m:ℝ)*log 2 ≤ X₁ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
  have hb : X₁ ≤ ((m:ℝ)+1)*log 2 :=
    ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (X₁/log 2))).le
  refine ⟨m,hm,?_,?_⟩
  · rw [← exp_log (by positivity : 0 < (2:ℝ)^m),log_pow,exp_le_exp]
    exact ha
  have hi : exp X₁ ≤ (2:ℝ)^(m+1) := by
    rw [← exp_log (by positivity : 0 < (2:ℝ)^(m+1)),log_pow,exp_le_exp]
    push_cast
    exact hb
  rw [one_div,inv_pow,exp_neg]
  exact inv_anti₀ (exp_pos _) (hi.trans (pow_le_pow_right₀ one_le_two (by omega)))

theorem block_range (hs : σ ∈ block n) : σ ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by positivity) hs.1,hs.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem small_power (hs : σ ∈ block n) {k : ℕ} (hk : k ≤ 80) :
    ((2:ℝ)^n)^k*σ ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ ((2:ℝ)^n)^k)).trans ?_
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity),← pow_mul]
  exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left n hk).trans_eq (Nat.mul_comm ..))

theorem move_small (hs : σ ∈ block n) (hj : 4*J*6^8 ≤ (2:ℝ)^n) :
    J*(6*(2:ℝ)^n)^8*σ ≤ 1/4 := by
  have hi := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^n)^8) (block_range hs).1.le)
  linarith only [hi,small_power hs (show 9 ≤ (80:ℕ) by decide)]

theorem absorb (hn : 1 ≤ n) (hs : σ ∈ block n) (hc : 0 ≤ C) (hk : 0 ≤ K) :
    C/((2:ℝ)^n)^4096*K ≤ C*K*((2:ℝ)^n)^16*σ^2 := by
  have hi : (((2:ℝ)^n)^4096)⁻¹ ≤ ((2:ℝ)^n)^16*σ^2 := by
    refine (inv_anti₀ (by positivity : 0 < ((2:ℝ)^n)^512)
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by decide))).trans ?_
    exact (Pole.absorb hn hs.1).trans (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (one_le_pow₀ one_le_two)))
  rw [div_eq_mul_inv,mul_right_comm, mul_assoc (C*K)]
  exact mul_le_mul_of_nonneg_left hi (mul_nonneg hc hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
