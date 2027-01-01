module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single centered product uses the even prediction estimate and no angular symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


open MeasureTheory Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar Polar)
variable {Z : Site → ℝ} {s₀ : ℝ} {i : Fin 3}

namespace Wall

variable (h : Wall F S r R)
include h


theorem centered (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    let Y := F.interaction z
    let A := (prediction F.A (Count.inner (exp F.t) r))^2
    |∫ η, Y η ∂F.ν.toMeasure| ≤ S.E.D*A ∧
    Forecast F (S.W*r) R (1+3*S.η)
      (S.E.C * (8192*r/R)^(1+3*S.η) * A)
      (Grid.centered F.ν Y) := by
  intro Y A
  let n := Count.inner (exp F.t) r
  have hn : 1 ≤ n := (Count.inner_bounds h.room).1
  have ha := annulus_of_radius h.room hz
  obtain ⟨hm,hb,hl,hg⟩ := S.E.estimate h.start ha h.scalar h.support
  have hs := Count.scalar_shift hn (Count.mem_annulus.mp ha).1 h.support h.scalar
  have hy : IsScalarProbe Y :=
    ⟨hs.bounded.mul h.scalar.bounded,⟨4096*n, fun _ _ e =>
      congrArg₂ (· * ·) (Count.local_shift hn (Count.mem_annulus.mp ha).1 h.support e)
        (dependsOn_box_mono (by omega : n ≤ 4096*n) h.support e)⟩,
      fun O σ τ he => congrArg₂ (· * ·) (hs.orthogonal O σ τ he) (h.scalar.orthogonal O σ τ he)⟩
  have he : Grid.centered F.ν Y = Gap.Infinity.reduced F.ν Y := by
    rw [Gap.Infinity.reduced,hy.internalAverage_eq]
  have hw := wall_room h.room S.E.large
    (mul_le_mul_of_nonneg_right S.wide.1 h.positive.le)
  have hi := (Nat.le_mul_of_pos_left _ S.E.large).trans hw
  have hp := S.E.price
  have hr := h.positive
  have hd := h.last_pos
  have hA : 0 ≤ A := sq_nonneg _
  refine ⟨hm,⟨h.mesh,⟨hb,⟨_,hl⟩,?_⟩,dependsOn_box_mono hi hl,?_,by positivity,?_⟩⟩
  · rw [he]
    exact Gap.Infinity.reduced_invariant F.ν hy.cylinder
  · rw [he]
    exact Gap.Infinity.reduced_mean F.ν hy.bounded
  intro u hu
  have ht := h.ratio hu (by linarith only [S.small.1]) S.even
  refine (hg _ (hw.trans (inner_mono F.t hu.1))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hp.le) hA).trans_eq ?_)
  ring

end Wall
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
