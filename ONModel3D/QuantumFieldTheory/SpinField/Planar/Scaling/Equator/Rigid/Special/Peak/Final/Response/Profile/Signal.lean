module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shift.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Represent any admissible test by a bounded continuous signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Response (Family)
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


theorem signal (hg : Test B x g) (hb : 1 ≤ B) : ∃ b : Response.Signal, ⇑b = g := by
  have hc : Continuous g := regular_continuous (K := 1) fun y z _ => by
    rw [one_mul]
    exact (hg.smooth y z).trans (rpow_le_rpow (div_nonneg dist_nonneg (zero_le_one.trans hb))
      (div_le_self dist_nonneg hb) (by norm_num))
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨g,hc⟩ 2 (fun y z => ?_),rfl⟩
  change dist (g y) (g z) ≤ _
  rw [Real.dist_eq]
  exact (abs_sub ..).trans (by linarith only [hg.bounded y,hg.bounded z])

theorem regular (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hB : 1 ≤ B)
    (h : ContDiff ℝ ∞ (Function.uncurry Ω₀)) (hg : Test B x g) (J : Site → ℝ)
    (i : Fin 3) : ContDiff ℝ ∞ (fun y => readWeighted F w (Ω₀ y) g J i) := by
  obtain ⟨b,rfl⟩ := signal hg hB
  rw [tangent_eq hν hρ hA hf h]
  exact ((contDiff_infty_iff_fderiv.mp (pure_smooth hν hρ hA hf h b J i)).2.comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

structure Lift (F : Frame) (w : Window) (a : ℝ) (c : Point 2)
    (q : E → Point 2 → ℝ) (r : E) (m : ℕ) (K D A U V : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry q)
  optic : Optics.Constants F.ν K
  rated : Rated F (m+1) A
  field : 1 ≤ w.f
  edge : w.f ≤ w.L
  positive : 1 ≤ D
  counter : 1 ≤ V
  height : Height w c U (q r)
  jet : Jet (shrink w w.L) q r m D
  drift : Drift F w a (q r) m V

def weightCost (m : ℕ) (D A K U V : ℝ) := tariff m (D+1) A K * U^3 * V

theorem Lift.cost (h : Lift F w a c q r m K D A U V) :
    1 ≤ weightCost m D A K U V :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (tariff_one m (by linarith only [h.positive]) h.rated.1 h.optic.price.1)
    (one_le_pow₀ h.height.size)) h.counter

theorem Lift.inputs (h : Lift F w a c q r m K D A U V)
    (hB : 1 ≤ B) {g : Response.Signal} (hg : Test B x g) :
    ∀ j, 0 < j → j ≤ m → ∀ v : Fin j → E × ℝ, (∀ i, ‖v i‖ ≤ 1) →
      Grade w c (iteratedFDeriv ℝ j (arrow h.optic.free w a (path_family h.smooth g) (r,0))
        (r,0) v) (weightCost m D A K U V) := by
  intro j hj hm v hv
  exact grade h.optic.free h.optic h.rated (path_family h.smooth g) h.field h.edge
    (by rw [path_zero]; exact h.height)
    (h.jet.path_bound (Family.joint h.smooth) hg hB)
    (by linarith only [h.positive]) (by rw [path_zero]; exact h.drift)
    h.counter hj hm v hv

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
