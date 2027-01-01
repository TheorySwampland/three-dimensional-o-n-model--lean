module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convert the normalized weighted response and its full derivative to
the actual aperture on the sampled frame. -/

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

variable {Ω₀ : E → Point 2 → ℝ} {Q : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}

variable {B₀ D₀ K₀ d₀ d₁ η ℓ δ ε : ℝ} {k : ℕ}

variable {W : Point 2 → ℝ}


def observe (F : Frame) (w : Window) (q : E → Point 2 → ℝ)
    (g : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :=
  fun r => readWeighted F w (q r) g J i

def value (F : Frame) (w : Window) (q : E → Point 2 → ℝ)
    (g : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) (r : E) (V : Fin k → E) :=
  iteratedFDeriv ℝ k (observe F w q g J i) r V

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem unit_observe (hb : 0 < B) (F : Frame) (w : Window) (q : E → Point 2 → ℝ)
    (g : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :
    observe F w q g J i =
      (B^2)⁻¹ • observe (Unit.frame F B) (Unit.window B w) (units B q) (Unit.test B g) J i := by
  funext r
  rw [Pi.smul_apply,smul_eq_mul,observe,observe,units,Unit.weighted hb]
  exact (inv_mul_cancel_left₀ (by positivity : B^2 ≠ 0) _).symm

theorem unit_value {w' : Window} (hb : 0 < B) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < (Unit.frame F B).ρ) (hA : IsBoundedObservable (Unit.frame F B).A)
    (hw : w' = Unit.window B w) (hf : 0 < w'.f)
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) (hg : Test B x g)
    (J : Site → ℝ) (i : Fin 3) (r : E) (V : Fin k → E) :
    value F w q g J i r V = (B^2)⁻¹ *
      value (Unit.frame F B) w' (units B q) (Unit.test B g) J i r V := by
  have ht : ContDiff ℝ ∞ (observe (Unit.frame F B) w' (units B q) (Unit.test B g) J i) :=
    regular (F := Unit.frame F B) hν hρ hA hf le_rfl (units_smooth hq B) (hg.normalize hb) J i
  rw [value,unit_observe hb,← hw,iteratedFDeriv_const_smul_apply (ht.contDiffAt.of_le
    (by simp)),_root_.smul_apply,smul_eq_mul]
  rfl

variable {s₀ : Rates}

def aperture (s : Rates) (M B : ℝ) := max (band s M).v (middle s M B)

theorem adjusted_window (s : Rates) (M : ℝ) (hb : 0 < B) :
    Moment.shifted s M B = Unit.window B (Offset.widen (band s M) (aperture s M B)) := by
  rw [Moment.shifted,adjusted,← middle_div hb,aperture]
  simp only [Offset.widen,Unit.window,max_div_div_right hb.le]

theorem small_window (s : Rates) (M : ℝ) (hb : B ∈ Ioc (0:ℝ) 1) :
    aperture s M B = (band s M).v := by
  refine max_eq_left (exp_le_exp.mpr ?_)
  change -s.b*M+log B/2 ≤ -s.b*M
  linarith only [log_nonpos hb.1.le hb.2]

theorem large_window (s : Rates) (M : ℝ) (hb : 1 ≤ B) :
    aperture s M B = middle s M B := by
  refine max_eq_right (exp_le_exp.mpr ?_)
  change -s.b*M ≤ -s.b*M+log B/2
  linarith only [log_nonneg hb]

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
