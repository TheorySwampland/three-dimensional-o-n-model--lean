module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Assembly.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Increase the common cost without changing the sampling time or the geometric source window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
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

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}

open Peak (Sample)
open Peak.Curvature
variable {o : Scene hν hS hp} {w : Window} {E : ℝ}


variable {σ : ℝ} {Z : Model ν (B+1) o.initial.g.cost} {r' : Rates} {j : Sample}

theorem shape_nonneg (hu : 0 < u) (x : Point 2) : 0 ≤ shape u x := by
  unfold shape
  positivity

theorem Bound.mono (h : Bound F w t σ E C) (hu : 0 < w.u) (hc : C ≤ D) :
    Bound F w t σ E D :=
  ⟨fun _ hy => (h.left _ hy).trans hc,
    fun _ hy _ hz => (h.left_change _ hy _ hz).trans
      (mul_le_mul_of_nonneg_right hc (rpow_nonneg (norm_nonneg _) _)),
    fun _ hy _ hx hp => (h.sensor _ hy _ hx hp).trans
      (mul_le_mul_of_nonneg_right hc (shape_nonneg hu _)),
    fun _ hy _ hz _ hx hp => (h.sensor_change _ hy _ hz _ hx hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (shape_nonneg hu _))
        (rpow_nonneg (norm_nonneg _) _)),
    fun _ hx => (h.far _ hx).trans hc⟩

theorem Time.mono (h : Time F w t b σ E C) (hu : 0 < w.u) (hc : C ≤ D) :
    Time F w t b σ E D :=
  ⟨fun _ hy => (h.left _ hy).trans
    (mul_le_mul_of_nonneg_right hc (rpow_nonneg (abs_nonneg _) _)),
    fun _ hy _ hx hp => (h.sensor _ hy _ hx hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (shape_nonneg hu _))
        (rpow_nonneg (abs_nonneg _) _))⟩

theorem increase {A' : ℝ} (ha : 0 ≤ A) (hb : A ≤ A') (hm : 0 ≤ M)
    (hγ : 0 < γ) (hs : 0 < a) :
    (A*exp (A*(γ*M)))*a ≤ A'*a*exp (A'*γ*M) := by
  rw [mul_right_comm A (exp _) a,mul_assoc A' γ M]
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (mul_nonneg hγ.le hm))
  have hp := ha.trans hb
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb hs.le) he (exp_pos _).le (mul_nonneg hp hs.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
