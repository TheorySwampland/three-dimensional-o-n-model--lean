module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Local.Zone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One uniform affine approximation for every admissible direction and every starting point in the controlled zone. -/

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

theorem Zone.regular_shift (hf : Zone F R t η f) (hg : Input R η g)
    (he : |e| ≤ 1) (hs : 2 ≤ s.H) :
    Single.Regular s (affine f g e) := by
  intro y hy
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hg.zero,mul_zero,add_zero,
    add_sub_right_comm (f y)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (hf.regular _ hy)
    ((mul_le_of_le_one_left (abs_nonneg _) he).trans (hg.local_bound y hy))).trans
    (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hs (by positivity))

def cost (s : Schedule ν B) (K D : ℝ) :=
  max 1 (remainder D (2*(2*(1+K))) (singleCost s))

def Approx (F : Frame) (a u t η R H : ℝ) (ω : Point 2 → ℝ) :=
  ∀ {f g : Point 2 → ℝ}, Zone F R t η f → Input R η g →
    First H (path F a u ω f g)

theorem approximate {s : Schedule F.ν (budget B)}
    (h : Optics.Constants F.ν B) (ha : Limit B η J) (hr : 1 ≤ R)
    (ht : t ∈ Icc (0:ℝ) 1)
    (hp : Station F s n m k a q d l u L Z E) (hρ : F.ρ = l^2)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) (hs : 2 ≤ s.H)
    (hk : Single.Pressure.Ratio F (budget B) K) (hK : 0 ≤ K) (ho : Order s K C D) :
    Approx F a u t η R (cost s K D) ω := by
  intro f g hf hg
  have hx (r) (hr' : |r| ≤ 1) := hf.active h ha hr ht hg hr'
  have h₀ : PositiveSource f (budget B) := by simpa [affine] using hx 0 (by norm_num)
  have hm := segment s.P.free hp.mesh.base.smooth hk h₀ hg.compact hx
    ⟨_,ha.majorant hr,hg.bound⟩
  obtain ⟨b,hb,hb'⟩ := (column hp hρ hc hm
    (fun _ he => hf.regular_shift hg he hs)).first hK ho
  exact ⟨b,hb.trans (le_max_right ..),fun x hy => (hb' x hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg x))⟩

theorem path_eval (F : Frame) (a u : ℝ) (ω f g : Point 2 → ℝ) (t : ℝ) :
    path F a u ω f g (2*t) = mean F a u ω (affine f g t) := by
  rw [path,mul_div_cancel_left₀ _ two_ne_zero]

theorem path_zero (F : Frame) (a u : ℝ) (ω f g : Point 2 → ℝ) :
    path F a u ω f g 0 = mean F a u ω f := by simp [path,affine]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
