module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Ends
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The common resources for the real numerator and both endpoint changes. -/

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


def index (n : ℕ) : ℝ := (53+14*n:ℕ)
def power (n : ℕ) (η α : ℝ) := (index n+4)/min η α
def toll (n : ℕ) (r : ℕ) (U : ℝ) := 50000*(U^r)^(index n+4)
def arcCost (n : ℕ) (U : ℝ) :=
  toll n 32 U + toll n 40 U + (toll n 40 U + toll n 40 U)

theorem power_pos (n : ℕ) {η : ℝ} (hη : 0 < η) (ha : 0 < α) :
    0 < power n η α := by
  unfold power index
  exact div_pos (by positivity) (lt_min hη ha)

structure Allowance (F : Frame) {B : ℝ} {G : Primitive.Control} (Y : Shell F.ν B G)
    (w : Window) (a M p C K D E₀ U α : ℝ) (n : ℕ) : Prop where
  optic : Optics.Constants F.ν K
  ready : Ready F Y.P K
  resources : Resources Y C (holderPrice K) D E₀ (Y.P.C^2) U
  near : Endpoint.nearCost Y ≤ U
  order : 80 ≤ (n:ℝ)*(Y.σ/2)
  decay : 0 < α
  exchange : F.NearExchange Y M a w.v D p

namespace Allowance
variable (h : Allowance F Y w a M p C K D E₀ U α n)
    (hp : Packet F Y w M a q₀ p C l)
    (hh : Height w c Z Ω) (hc : Continuous Ω)
    (hs : ∀ R ≥ U, Length F w Ω M p R) (ht : Ends F w a Ω L c x U E₀ α)
    (hj : Suitable F 1 c J) (hd : Accept w L c x d)
include h hp hh hc hs ht hj hd

theorem basic (i : Fin 3) :
    Controlled (toll n 32 U) (power n Y.η α)
      (weighted F w a (F.source (cut w.f) Ω) Ω J i (input w d)) := by
  have ho := h.optic
  have hB : 0 ≤ B := by linarith only [h.ready.1]
  have hH := (holderPrice_pos ho.price.1).le
  have hy := hh.sourceData ho hc hp.test h.ready.2.1 hd
  have hw := hh.patch ho hc hp.test h.ready hd
  exact Trial.control (n := n) hp hB hH h.resources (by linarith only [h.order])
    h.decay h.exchange hy hs (fun _ _ => Trial.envelope hw rfl) hj (ht.ordinary hd hj i)

theorem marked (hq : q₀ ≤ 1/8) (i : Fin 3) (e : Mode) (he : Active e) :
    Controlled (toll n 40 U) (power n Y.η α)
      (fun t => Endpoint.read F w a (affine (F.source (cut w.f) Ω) (input w d) (t/2))
        Ω (multiplier F w J d e) i e * partition F (F.source (cut w.f) Ω) (input w d) t) := by
  have ho := h.optic
  have hB : 0 ≤ B := by linarith only [h.ready.1]
  have hH := (holderPrice_pos ho.price.1).le
  have hy := hh.sourceData ho hc hp.test h.ready.2.1 hd
  have hw := hh.patch ho hc hp.test h.ready hd
  exact Endpoint.control hp hB hH h.resources h.near h.order h.decay hq hy hs hw he
    (hd.bound hj e) (ht.marked hd (hd.bound hj e) i)

end Allowance
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
