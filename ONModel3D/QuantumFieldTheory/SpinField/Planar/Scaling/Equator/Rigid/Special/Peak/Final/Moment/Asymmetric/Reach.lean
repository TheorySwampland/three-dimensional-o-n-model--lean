module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Return both estimates to physical units. The center box in scaled
coordinates is exactly the box used for the core prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

structure Reach (F : Frame) (z : Site) (f : Point 2 → ℝ) (Y : Observable)
    (M B R P C p K W : ℝ) : Prop where
  large : Unit.Large F z f Y M B R P C
  free : IsFreeBoundaryState betaChi F.ν
  passage : Passage F.ν p K W
  time : W ≤ exp F.t
  far : W ≤ R/B

namespace Reach

variable (h : Reach F z f Y M B R P C p K W)
include h

theorem smooth : (frame F B).ρ ∈ Ioc (0:ℝ) (1/10^10) :=
  ⟨div_pos h.large.smooth.1 (zero_lt_one.trans_le h.large.unit),
    (div_le_self h.large.smooth.1.le h.large.unit).trans h.large.smooth.2⟩

theorem clock : W ≤ exp (frame F B).t := by
  rw [Unit.time (zero_lt_one.trans_le h.large.unit)]
  exact h.time.trans (le_mul_of_one_le_right (exp_pos _).le h.large.unit)

theorem tail (hx : Enclosed F B z R f X V) (hh : H ∈ Ioc (0:ℝ) 1) (hl : Light B H f)
    (hj : F.mass f ≤ J) :
    |Source.Expansion.raw F (field F R z f) (X*shift z Y) - signal F (field F R z f) X Y z B| ≤
      K*V*J*(C*H)*P*(R/B)^(-p) := by
  have hb := zero_lt_one.trans_le h.large.unit
  have he := h.passage.tail (F := frame F B) rfl h.smooth h.clock z
  rw [Unit.distance hb,h.large.distance] at he
  have hh' := he h.far (scaled h.large h.free hx hh hl hj)
  unfold signal at hh' ⊢
  rw [Unit.outer hb,Unit.raw hb,Unit.truncated hb,mul_one,Unit.raw hb] at hh'
  exact hh'

theorem first (hx : IsBoundedObservable X) (hs : DependsOn X (box (Center.screen F B) : Set Site)) :
    |Gap.pairing F.ν X (shift z Y)| ≤ K*prediction X (Center.screen F B)*P*(R/B)^(-p) := by
  have hb := zero_lt_one.trans_le h.large.unit
  have he := h.passage.first (F := frame F B) rfl h.smooth h.clock z
  rw [Unit.distance hb,h.large.distance] at he
  have hn : Center.screen (frame F B) 1 = Center.screen F B := by
    unfold Center.screen Count.inner
    rw [Unit.time hb,show (1:ℝ)/64 * (exp F.t*B) = B/64*exp F.t by ring]
  have hh := he h.far h.large.distant hx
  rw [hn] at hh
  exact hh hs

end Reach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
