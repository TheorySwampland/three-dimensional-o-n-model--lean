module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single cutoff box covers the analytic and real sums at both apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Offset

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule)
open Source.Tail (Patch)
open Variation (Power)
open Moment.Endpoint (Mode)

theorem sum_series {ι : Type} (s : Finset ι) {y : ι → ℝ → ℝ}
    (h : ∀ j ∈ s, Series C (y j)) : Series (s.card*C) (fun t => ∑ j ∈ s, y j t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hh : Series 0 (fun _ => 0) :=
      ⟨fun _ => 0,fun _ => abs_zero.le,fun _ _ => by simp⟩
    simpa using hh
  | @insert j s hj ih =>
    have hu := h j (Finset.mem_insert_self ..)
    have hv := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert hj,add_comm C] using hu.add hv

variable {T : Site → ℝ → ℝ}

theorem sum_charge (hr : 1 ≤ R*exp F.t) (hj : ∀ z, |J z| ≤ 1) (hc : 0 ≤ C)
    (hu : ∀ z, Trim.useAt F w i R⁻¹ R z → Series C (T z)) :
    Series (27*9^3*R^4*C) (Trim.band F w J i T R⁻¹ R) := by
  classical
  refine Series.mono (sum_series (Trim.belt F w i R⁻¹ R)
    (y := fun z t => J z * coefficient F w.a w.L i z * T z t) ?_)
      (Trim.volume_budget hr w i R⁻¹ hc)
  intro z hz
  have hs := (Finset.mem_filter.mp hz).2
  have hv := Trim.weight_le hs (hj z)
  exact ((hu z hs).scale _).mono (mul_le_mul_of_nonneg_right hv hc)

def entry (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ) (v : ℝ)
    (e : Mode) (z : Site) (t : ℝ) :=
  Endpoint.curve F (widen w v) a f ω g e z t - Endpoint.curve F w a f ω g e z t

theorem Setup.whole (h : Setup F Y w M a q p C l H R f ω g) (J : Site → ℝ)
    (i : Fin 3) (v : ℝ) (e : Mode) :
    gap F w a f ω g J i v e =
      Trim.band F w J i (entry F w a f ω g v e) R⁻¹ R := by
  classical
  have hl := zero_lt_one.trans_le (h.packet.test.trans h.packet.edge)
  have ha := (exp_pos _).trans_le h.packet.range
  have hb := pos_of_mul_pos_right (ha.trans_le
    (h.packet.aperture.trans (h.packet.inner.trans h.packet.outer))) Y.fraction.1.le
  funext t
  simp only [gap,Endpoint.read,widen,← Finset.sum_sub_distrib,Finset.sum_mul,
    Trim.band,Trim.belt,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : coefficient F w.a w.L i z = 0
  · simp [hz,Trim.useAt]
  have he : Trim.useAt F w i R⁻¹ R z := by
    refine ⟨hz,?_,?_⟩
    · apply lt_of_le_of_lt h.lower
      by_contra! hn
      exact hz (by simp [Source.Insertion.coefficient,Equator.Quiet.Profile.Insertion.cut_one hb hn])
    refine le_trans ?_ h.higher
    by_contra! hn
    exact hz (by simp [Source.Insertion.coefficient,Equator.Quiet.Profile.Insertion.cut_zero hl hn.le])
  rw [ite_eq_left he]
  simp only [entry,Endpoint.curve,widen]
  ring

end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
