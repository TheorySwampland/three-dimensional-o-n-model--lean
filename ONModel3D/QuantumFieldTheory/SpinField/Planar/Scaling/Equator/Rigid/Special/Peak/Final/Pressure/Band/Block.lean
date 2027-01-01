module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Band.Index
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the uniform perturbation estimate on each dyadic curvature interval after discarding only the remote terms. -/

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

def Covers (F : Frame) (t b C R₀ X₁ : ℝ) :=
  ∀ R ∈ Icc R₀ (exp X₁), ∀ σ ∈ Icc (0:ℝ) 1, σ*R^2 ≤ 1 →
    Placement F 1 R b C 4096 (cap F (6*R) t σ)

def bandCost (s : Schedule ν B) (K C J D : ℝ) :=
  C*singleCost s + 8*cost s K D*J^2*(6:ℝ)^16

theorem band {s : Schedule F.ν (budget B)} {R₀ : ℝ}
    (h : Optics.Constants F.ν B) (ha : Limit B η J) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : Station F s m k n₁ a q τ l w.u L Z E)
    (hρ : F.ρ = l^2) (hc : |F.correction 1 0 (fun _ => t)/a| ≤ s.D)
    (hh : 2 ≤ s.H) (hh' : B*B^2 ≤ s.H)
    (hk : Single.Pressure.Ratio F (budget B) K) (hK : 0 ≤ K) (ho : Order s K A D)
    (hs : Covers F t b C R₀ X₁) (hC : 0 ≤ C)
    (hw : 24*exp X₁ ≤ w.f)
    (hn : 1 ≤ n) (hj : 4*J*6^8 ≤ (2:ℝ)^n) (hr : (2:ℝ)^n ∈ Icc R₀ (exp X₁)) :
    ∃ c d : ℝ, ∀ σ ∈ block n, |read F w a t σ-(c+d*σ)| ≤
      bandCost s K C J D*((2:ℝ)^n)^16*σ^2 := by
  have hR : 1 ≤ (2:ℝ)^n := one_le_pow₀ one_le_two
  have h₁ : 1 ≤ 6*(2:ℝ)^n := by linarith only [hR]
  have hv : Approx F a w.u t η (6*(2:ℝ)^n) (cost s K D) (fun _ => t) :=
    approximate h ha h₁ ht hp hρ hc hh hk hK ho
  obtain ⟨d,hd⟩ := Approx.local_estimate h ha h₁ ht hv (le_max_left ..)
  refine ⟨mean F a w.u (fun _ => t) (cap F (6*(2:ℝ)^n) t 0),d,fun σ hσ => ?_⟩
  have hi := block_range hσ
  have h₀ := hs _ hr σ ⟨hi.1.le,hi.2⟩
    (by rw [mul_comm]; exact small_power hσ (by decide))
  have hx := truncation h hp hc hh' hR
    (show 24*(2:ℝ)^n ≤ w.f by linarith only [hw,hr.2]) ht.1 ⟨hi.1.le,hi.2⟩ h₀
  refine (abs_sub_le _ _ _).trans ((add_le_add
    (hx.trans (absorb hn hσ hC (Single.single_nonneg s)))
    (hd σ hi (move_small hσ hj))).trans_eq ?_)
  unfold bandCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
