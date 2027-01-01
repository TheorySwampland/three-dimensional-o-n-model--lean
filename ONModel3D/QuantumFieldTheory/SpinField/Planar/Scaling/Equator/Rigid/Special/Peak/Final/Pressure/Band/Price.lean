module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Band.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate the physical curvature levels and restore the scale at the actual time. -/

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

def Integrated (K D : ℝ) (n₀ : ℕ) :=
  ∀ {f : ℝ → ℝ} {n₁ : ℕ}, n₀ ≤ n₁ →
    (∀ s ∈ Icc ((1/2:ℝ)^(80*n₁+160)) 1, |f s| ≤ K) →
    (∀ n ∈ Icc n₀ n₁, ∃ a b : ℝ, ∀ s ∈ block n, |f s-(a+b*s)| ≤ K*((2:ℝ)^n)^16*s^2) →
    ∃ a b : ℝ, |a| ≤ D ∧ |b| ≤ D ∧
      ∀ s ∈ Icc ((1/2:ℝ)^(80*n₁+160)) 1, |f s-(a+b*s)| ≤ D*s^(7/4:ℝ)

theorem Integrated.price {f : ℝ → ℝ} (h : Integrated K D n₀)
    (hx : 0 ≤ X₁) (hl : (n₀:ℝ)*log 2 ≤ X₁)
    (hh : ∀ σ : ℝ, 0 < σ → |f σ| ≤ K*max 1 σ)
    (hb : ∀ n ≥ n₀, (2:ℝ)^n ≤ exp X₁ →
      ∃ a b : ℝ, ∀ σ ∈ block n, |f σ-(a+b*σ)| ≤ K*((2:ℝ)^n)^16*σ^2) :
    Seam.Priced (max D K) X₁ f := by
  obtain ⟨m,hm,hu,hv⟩ := levels hx hl
  obtain ⟨a,b,ha,hb',he⟩ := h (f := f) hm (fun σ hs => by
    simpa only [max_eq_left hs.2,mul_one] using hh σ (lt_of_lt_of_le (by positivity) hs.1))
    (fun n hn => hb n hn.1 ((pow_le_pow_right₀ one_le_two hn.2).trans hu))
  refine ⟨a,b,ha.trans (le_max_left ..),hb'.trans (le_max_left ..),fun σ hs => ?_,
    fun σ hs => ?_⟩
  · have hp := (exp_pos _).trans_le hs.1
    exact (he σ ⟨hv.trans hs.1,hs.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hp := zero_lt_one.trans_le hs.1
  simpa only [max_eq_right hs.1] using (hh σ hp).trans
    (mul_le_mul_of_nonneg_right (le_max_right D K) (le_max_of_le_left zero_le_one))

theorem priced (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (hK : 0 ≤ K)
    (hp : Seam.Priced K X₁ (read F w a t)) :
    Seam.Priced (exp 3*K*a) X₁ (Seam.P F w t) := by
  obtain ⟨b,d,hb,hd,hs,hl⟩ := hp
  have he : exp (3*t)*a*K ≤ exp 3*K*a :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (show 3*t ≤ 3 by linarith only [ht.2])) ha.le) hK).trans_eq (by ring)
  have aux {x} (hx : |x| ≤ K) : |exp (3*t)*a*x| ≤ exp 3*K*a := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < exp (3*t)*a)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans he
  refine ⟨_,_,aux hb,aux hd,fun σ hσ => ?_,fun σ hσ => ?_⟩
  · have hσ' := (exp_pos _).trans_le hσ.1
    rw [identity ha ht.1, mul_assoc (exp (3*t)*a) d,← mul_add,← mul_sub,
      abs_mul,abs_of_pos (by positivity : 0 < exp (3*t)*a)]
    refine (mul_le_mul_of_nonneg_left (hs σ hσ) (by positivity : 0 ≤ exp (3*t)*a)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  rw [identity ha ht.1,abs_mul,abs_of_pos (by positivity : 0 < exp (3*t)*a)]
  refine (mul_le_mul_of_nonneg_left (hl σ hσ) (by positivity : 0 ≤ exp (3*t)*a)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (zero_le_one.trans hσ.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
