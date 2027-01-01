module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Signed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Return the affine variation and the two marked terms to the
physical magnetic response. The window change does not alter the
drive on the support of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

open UnitPrice (Ready high)
variable {X A d β η P T V N₀ : ℝ} {b' : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Insertion (driveTest)

variable (h : Basis F Y w M a q p C l d e A E X K P α β n L ℓ c x ω)
include h

namespace Basis

theorem response (hg : Test 1 x g) (i : Fin 3) (v : Window) (hv : 0 < v.f) :
    read F v ω g i / a^2 =
      derivative F v a (UnitPrice.profile F v ω) ω 1 i (driveTest F (UnitPrice.profile F v ω) ω g)
        - endpoint F v a (UnitPrice.profile F v ω) ω g 1 i := by
  have ho : Continuous ω := by simpa only [Chart.lengths] using h.shape.continuous h.range
  have hu : Continuous g := regular_continuous (K := 1) fun y z _ => by
    simpa only [one_mul,div_one] using hg.smooth y z
  rw [← read_one]
  exact unpack h.ready.free h.ready.cap h.ready.bounded (cut_smooth _).continuous
    (cut_compact hv) ho hu (fun _ => 1) i a

theorem drive_bound (hg : Test 1 x g) (hs : Signed T)
    (hv : 0 ≤ V) (hc : Test.Checks
      (linear F w (shrink w ℓ) a (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) ω i) x V) :
    |linear F w (shrink w ℓ) a (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) ω i
      (driveTest F (UnitPrice.profile F w ω) ω g)| ≤ T*Chart.tariff A*V := by
  obtain ⟨y,hy,he⟩ := Chart.drive_test h.ready.optics h.shape h.range hg h.ready.packet.test
  have hh := Chart.tail_mem h.range.size c x
  have hp := Chart.tariff_pos h.ready.optics.price.1
  have hf := (Chart.positive h.ready.optics h.shape h.range h.ready.packet.test).toCompactSource
  have hf' := (Chart.positive (w := shrink w ℓ) h.ready.optics h.shape h.range h.large).toCompactSource
  have hb := hy.shrink (t := Chart.tail L c x) ⟨hh.1.le,hh.2⟩
  rw [show UnitPrice.profile F w ω = F.source (cut w.f) ω by rfl,he,one_rpow,mul_one]
  exact hs h.ready.cap h.ready.bounded hf hf' hp.le hv hc hb

theorem combine (hg : Test 1 x g) (hs : Signed T)
    (hv : 0 ≤ V) (hc : Test.Checks
      (linear F w (shrink w ℓ) a (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) ω i) x V)
    (he : |endpoint F w a (UnitPrice.profile F w ω) ω g 1 i -
      endpoint F (shrink w ℓ) a (UnitPrice.profile F (shrink w ℓ) ω) ω g 1 i| ≤ H) :
    |read F w ω g i-read F (shrink w ℓ) ω g i| ≤ (T*Chart.tariff A*V+H)*a^2 := by
  have ha := sq_pos_of_pos h.ready.positive
  rw [← div_le_iff₀ ha,← abs_of_pos ha,← abs_div,sub_div,
    h.response hg i w (zero_lt_one.trans_le h.ready.packet.test),
    h.response hg i (shrink w ℓ) h.positive,← h.drive hg,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (h.drive_bound hg hs hv hc) he)

end Basis
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
