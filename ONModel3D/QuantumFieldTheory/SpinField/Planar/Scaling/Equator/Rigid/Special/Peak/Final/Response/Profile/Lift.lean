module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the physical window and for the price of
moving just the second aperture. -/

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


variable {k : ℕ} {W : ℝ}

def amount (m : ℕ) (H D A K : ℝ) := orders m * (H * (tariff m (D+1) A K)^m)

theorem enlarge (hm : j ≤ m) (hH : 1 ≤ H) (hD : 1 ≤ D) (ha : 1 ≤ A) (hk : 1 ≤ K)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 0 ≤ W) :
    a^2 * (orderPrice j * (H*weightCost m D A K U V^m*W)) ≤
      a^2 * amount m H D A K * (U^3*V)^m * W := by
  have ht := tariff_one m (by linarith only [hD] : 1 ≤ D+1) ha hk
  have hx := zero_le_one.trans ht
  have hy := zero_le_one.trans hH
  unfold weightCost
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (orders_le hm) (by positivity)) (sq_nonneg a)).trans_eq ?_
  unfold amount
  simp only [mul_pow]
  ring

theorem Lift.bound (h : Lift F w a c q r m K D A U V)
    (hr : Allowance F Y w a M p C K Q E₀ Z α n)
    (hp : Packet F Y w M a q₀ p C l) (hq : q₀ ≤ 1/8)
    (hs : ∀ R ≥ Z, Length F w (q r) M p R) (ht : Ends F w a (q r) L c x Z E₀ α)
    (hj : Suitable F 1 c J) (i : Fin 3) (hg : Test 1 x g) (ha : 1 ≤ L)
    (hH : 1 ≤ H) (hc : ∀ j, 0 < j → j ≤ m →
      uniformPrice (power n Y.η α) (4*Y.P.C^2) j H)
    (hm : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ k (fun t => readWeighted F w (q t) g J i) r v| ≤
      a^2 * amount m H D A K * (U^3*V)^m * arcCost n Z := by
  obtain ⟨b,rfl⟩ := signal hg le_rfl
  have he := hr.arcs hp hq h.height ((Family.joint h.smooth).spatial r) hs ht hj i
  exact (price h.optic.free hr.ready.2.2.1 (frame_bound hp) h.smooth b hp.slice.size
    (zero_lt_one.trans_le h.field) h.edge r J i ha hm hH h.cost hc he
    (h.inputs le_rfl hg) v hv).trans (enlarge hm hH h.positive h.rated.1 h.optic.price.1
      h.height.size h.counter (arcCost_nonneg _ hr.resources.inner.one))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
