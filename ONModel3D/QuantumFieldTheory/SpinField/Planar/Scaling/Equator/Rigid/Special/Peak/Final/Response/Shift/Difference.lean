module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shift.Arc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact expansion of the difference of the two normalized readers.
Only the unmarked arc requires a constant subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}

open Moment.Trial (Length Resources)
open Moment.Endpoint (Mode Active Bound)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Interpolate (Controlled)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {J : Site → ℝ}
  {p l R Z V q₀ M₀ E₀ : ℝ} {i : Fin 3} {e : Mode}

open Moment.Offset (widen)
namespace Shift

variable {J₁ : Site → ℝ} {b : State w} {σ : ℝ}


def difference (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (v : ℝ) (b : State w) :=
  reader F (widen w v) a Ω J i b - reader F w a Ω J i b

def plain (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (v : ℝ) (b d : State w) (t : ℝ) :=
  Offset.gap F w a (input w b) Ω (input w d) J i v (false,false) t -
    (reading F (widen w v) a (input w b) Ω J i - reading F w a (input w b) Ω J i) *
      partition F (input w b) (input w d) t

def marked (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (v : ℝ) (b d : State w) (e : Mode) :=
  Offset.gap F w a (input w b) Ω (input w d) (multiplier F w J d e) i v e

theorem unmarked :
    Endpoint.read F w a f Ω J i (false,false) = reading F w a f Ω J i := by
  simp only [Endpoint.read,reading,Source.Cloud.pair_leg,Endpoint.pair,
    Endpoint.sensor,Bool.false_eq_true,ite_false,Source.Expansion.actual]

theorem plain_eq :
    plain F w a Ω J i v b d t =
      weighted F (widen w v) a (input w b) Ω J i (input w d) t -
      weighted F w a (input w b) Ω J i (input w d) t := by
  rw [plain,Offset.gap,unmarked,unmarked,weighted,weighted,change,change]
  ring

theorem marked_eq :
    marked F w a Ω J i v b d e t =
      roll F (widen w v) a Ω J i b d e t - roll F w a Ω J i b d e t := by
  rw [marked,Offset.gap,sub_mul]
  rfl

theorem expand (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : 0 < w.f) (hb : b.2 = 0) (a v : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (d : State w) (t : ℝ) :
    let Q := marked F w a Ω J i v b d
    inc (difference F w a Ω J i v) b d t * partition F (input w b) (input w d) t =
      (plain F w a Ω J i v b d t - half (Q (false,true)) t) -
        half (fun x => Q (true,false) x - half (Q (true,true)) x) t := by
  intro Q
  have hh := formula hρ hA (w := widen w v) hf (b := b) hb a Ω d J i t
  have hu := formula hρ hA hf hb a Ω d J i t
  rw [plain_eq]
  simp only [Q,half,marked_eq]
  simp only [half,inc] at hh hu
  simp only [inc,difference]
  rw [show input (widen w v) b = input w b from rfl,show input (widen w v) d = input w d from rfl] at hh
  linear_combination (norm := ring!) hh - hu

end Shift
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
