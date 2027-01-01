module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Local.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taylor control of the true truncated mean by traversing the linear term and then the second-order residual. -/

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

theorem Approx.local_estimate (h : Optics.Constants F.ν B) (ha : Limit B η J) (hr : 1 ≤ R)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : Approx F a u t η R H ω) (hH : 1 ≤ H) :
    ∃ b : ℝ, ∀ σ ∈ Ioc (0:ℝ) 1, J*R^8*σ ≤ 1/4 →
    |mean F a u ω (cap F R t σ) - (mean F a u ω (cap F R t 0)+b*σ)| ≤
      (8*H*J^2)*R^16*σ^2 := by
  have hs := slope_input h ha hr ht.1
  obtain ⟨b,_,hb⟩ := hp (flat h ha hr ht) hs
  let A := J*R^8
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le ha.large (one_le_pow₀ hr)
  have hA₀ := zero_lt_one.trans_le hA
  have hh := zero_lt_one.trans_le hH
  refine ⟨b*2*A,fun σ hσ hu => ?_⟩
  have h₀ := hσ.1
  have h₁ : |2*(A*σ)| ≤ 1/2 := by
    rw [abs_of_pos (by positivity)]
    change A*σ ≤ 1/4 at hu
    linarith only [hu]
  have h₂ : |2*(A*σ^2)| ≤ 1/2 := by
    rw [abs_of_pos (by positivity)] at h₁ ⊢
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right h₀.le hσ.2 : σ^2 ≤ σ)
      hA₀.le) zero_le_two).trans h₁
  have h₃ := hb _ h₁
  rw [path_eval,path_zero] at h₃
  have h₄ := (hp (moved h ha hr ht hs
    (show |A*σ| ≤ 1 by rw [abs_of_pos (by positivity)]; exact hu.trans (by norm_num)))
    (rest_input h ha hr ht.1 h₀)).change h₂
  rw [path_eval,path_zero,abs_of_pos (show 0 < 2*(A*σ^2) by positivity)] at h₄
  rw [decompose (zero_lt_one.trans_le ha.large) (zero_lt_one.trans_le hr) h₀]
  let X := mean F a u ω (affine (cap F R t 0) (slope F t R J) (A*σ))
  refine (abs_sub_le _ X _).trans ((add_le_add h₄ (show |X - (mean F a u ω (cap F R t 0)+b*2*A*σ)| ≤ H*(2*(A*σ))^2 from ?_)).trans ?_)
  · rw [show X - (mean F a u ω (cap F R t 0)+b*2*A*σ) =
      X - mean F a u ω (cap F R t 0)-b*(2*(A*σ)) by ring]
    exact h₃
  have h₅ : A ≤ A^2 := by rw [sq]; exact le_mul_of_one_le_left hA₀.le hA
  have h₆ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ hh.le) (sq_nonneg σ)
  change 2*H*(2*(A*σ^2)) + H*(2*(A*σ))^2 ≤ _
  rw [show 8*H*J^2*R^16*σ^2 = 8*H*A^2*σ^2 by unfold A; ring]
  linarith only [h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
