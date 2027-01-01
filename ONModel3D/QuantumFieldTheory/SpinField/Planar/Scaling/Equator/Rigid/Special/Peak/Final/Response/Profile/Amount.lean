module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Evaluate the shifted price on the unscaled lattice. -/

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


variable {k : ℕ}

theorem Lift.shift (h : Lift F w a c q r m K D A U V)
    (hp : Packet F Y w M a q₀ p C l) (hr : Ready F Y.P K)
    (hs : Length F w (q r) M p R) (hu : Trial.Budget Y C (holderPrice K) R)
    (hM : Y.P.C^2 ≤ R) (hw : R⁻¹ ≤ w.a) (hf : 4*w.L ≤ R)
    (ht : v ∈ Icc w.v w.u) (ht' : v ∈ Ioc (0:ℝ) 1) (hl : v^3 ≤ l)
    (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) (hB : 1 ≤ B) (hg : Test B x g)
    (hH : 1 ≤ H) (hc : ∀ j, 0 < j → j ≤ m →
      uniformPrice (Shift.exponent Y.σ) (4*Y.P.C^2) j H)
    (hm : k+1 ≤ m) (b : Fin k → E) (hb : ∀ i, ‖b i‖ ≤ 1) :
    |iteratedFDeriv ℝ k (fun t => readWeighted F (Offset.widen w v) (q t) g J i) r b -
      iteratedFDeriv ℝ k (fun t => readWeighted F w (q t) g J i) r b| ≤
      a^2 * amount m H D A K * (U^3*V)^m * (11*R^101*v^(Y.σ/4)) := by
  obtain ⟨u,rfl⟩ := signal hg hB
  have he := Shift.arcs (L := 1) hp h.optic hr h.height ((Family.joint h.smooth).spatial r)
    hs hu hM hw hf ht ht' hl hj i x
  have hR : 0 < R := by linarith only [hu.base]
  have h₀ := ht'.1
  exact (Shift.price v h.optic.free hr.2.2.1 (frame_bound hp) h.smooth u hp.slice.size
    (zero_lt_one.trans_le h.field) h.edge r J i le_rfl hm hH h.cost hc he
    (h.inputs hB hg) b hb).trans (enlarge hm hH h.positive h.rated.1 h.optic.price.1
      h.height.size h.counter (by positivity))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
