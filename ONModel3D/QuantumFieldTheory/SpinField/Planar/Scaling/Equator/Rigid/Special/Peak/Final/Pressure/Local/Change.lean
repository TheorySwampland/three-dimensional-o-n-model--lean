module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Local.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A screened inner cap changes the central normalized reading by a single screening cost. -/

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

theorem compare (hp : Placement F 1 R b C m f)
    (hν : IsFreeBoundaryState betaChi F.ν) (hf : PositiveSource f B) (hg : PositiveSource g L)
    (hr : 1 ≤ R) (he : f ≤ g) (hl : ∀ y, ‖y‖ ≤ 6*R → g y = f y)
    (hu : 8*d ≤ 1) (hv : 0 < u) (hw : 4*u ≤ 1)
    (hx : Paid (F.region 0 d) (F.site f) (leg F a u 0 f ω) K) :
    |mean F a u ω g - mean F a u ω f| ≤ C/R^m * K := by
  obtain ⟨k,j,hk,hj,hS⟩ := hp.placed
  have hi : F.region 0 d ⊆ box k := by
    rw [Frame.origin_region]
    have hm : ⌈8*d*exp F.t⌉₊ ≤ k := Nat.ceil_le.mpr
      ((mul_le_mul_of_nonneg_right hu (exp_pos F.t).le).trans hk)
    intro z hz
    exact mem_box_norm.mpr ((mem_box_norm.mp hz).trans (Nat.cast_le.mpr hm))
  have hh := Frame.paid_change_source hν hp.smooth hf.toCompactSource hg.toCompactSource
    hf.nonneg he hS hi hx (fun y h => hl y (by
      linarith only [h,hp.fine,(div_le_iff₀ (exp_pos F.t)).mpr hj,hr]))
  have heq : leg F a u 0 g ω = leg F a u 0 f ω :=
    Source.Strong.local_leg hv (by rw [Frame.position_zero,norm_zero]; linarith only [hw,hr]) hl
  rw [show F.mean g (leg F a u 0 f ω) = F.mean g (leg F a u 0 g ω) by rw [heq]] at hh
  simp only [leg,Source.Insertion.mean_smul,← div_eq_inv_mul] at hh
  exact hh

theorem cap_inside (hr : 1 ≤ R) (hw : 24*R ≤ w.f)
    (y : Point 2) (hy : ‖y‖ ≤ 6*R) :
    cap F w.f t σ y = cap F (6*R) t σ y := by
  have hn : 0 < w.f := by linarith only [hw,hr]
  have hk : ‖y‖ ≤ w.f := by linarith only [hw,hr,hy]
  rw [cap,cap,cut_one hn hk,cut_one (by linarith only [hr]) hy]

theorem cap_le (hr : 1 ≤ R) (hw : 24*R ≤ w.f) :
    cap F (6*R) t σ ≤ cap F w.f t σ := by
  intro y
  have hn : 0 < w.f := by linarith only [hw,hr]
  refine mul_le_mul_of_nonneg_right ?_ (value_pos ..).le
  by_cases hy : ‖y‖ ≤ w.f
  · rw [cut_one hn hy]
    exact (cut_mem ..).2
  rw [cut_zero (by linarith only [hr] : 0 < 6*R) (by linarith only [hy,hw] : 4*(6*R) ≤ ‖y‖)]
  exact (cut_mem ..).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
