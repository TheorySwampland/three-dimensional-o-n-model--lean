module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Local.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the actual central reading and estimate its truncation on a screened ball. -/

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

def read (F : Frame) (w : Window) (a t σ : ℝ) :=
  mean F a w.u (fun _ => t) (cap F w.f t σ)

theorem identity (ha : 0 < a) (ht : 0 ≤ t) (σ : ℝ) :
    Seam.P F w t σ = exp (3*t)*a * read F w a t σ := by
  have he : Single.length t σ 0 (F.position 0) = t := by
    rw [Frame.position_zero,Single.length,add_zero,Source.Motion.D,Source.Motion.Q,
      show Source.quadratic (exp (-t) • (0:Point 2)) = 0 from radial_zero ht]
    simp
  rw [Seam.P,Single.one,read,mean,cap_eq,mul_assoc,mul_div_cancel₀ _ ha.ne']
  simp only [Frame.one,Frame.insert,Frame.correction,he]

theorem truncation {s : Schedule F.ν (budget B)} (h : Optics.Constants F.ν B)
    (hp : Station F s n m k a q τ l w.u L Z E)
    (hc : |F.correction 1 0 (fun _ => t)/a| ≤ s.D)
    (hh : B*B^2 ≤ s.H)
    (hr : 1 ≤ R) (hw : 24*R ≤ w.f) (ht : 0 ≤ t) (hs : σ ∈ Icc (0:ℝ) 1)
    (hscr : Placement F 1 R b C 4096 (cap F (6*R) t σ)) :
    |read F w a t σ - mean F a w.u (fun _ => t) (cap F (6*R) t σ)| ≤
      C/R^4096*singleCost s := by
  have he : 1 ≤ 6*R := by linarith only [hr]
  have hf := cap_priced h he ht hs.1
  have hg := cap_priced h (show 1 ≤ w.f by linarith only [hr,hw]) ht hs.1
  have hi : Single.Regular s (cap F (6*R) t σ) := by
    intro y hy
    have hb := zero_lt_one.trans_le h.price.1
    exact (cap_regular h he ht hs.1 y hy).trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by positivity : 0 ≤ B*B^2) hs.2).trans hh) (by positivity))
  exact compare hscr h.free hf hg hr (cap_le hr hw) (cap_inside hr hw)
    (by linarith only [Single.fixed_small s.T, Single.fixed_pos s.T])
    hp.pos (by linarith only [hp.thin,hp.pos]) (hp.single hf hi hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
