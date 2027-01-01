module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both long-distance estimates use the same family. A closed gate
makes every later contribution vanish. -/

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


def Ends (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ)
    (L : ℝ) (c x : Point 2) (U E₀ α : ℝ) :=
  ∀ d, Accept w L c x d → ∀ R ≥ U, ∀ t ∈ Icc (0:ℝ) 1,
    ∀ e : Mode, ∀ J, Bound F e J → (∀ z, J z ≠ 0 → R ≤ ‖F.position z‖) → ∀ i,
      |Endpoint.read F w a (affine (F.source (cut w.f) Ω) (input w d) t) Ω J i e| ≤ E₀*R^(-α)

theorem closed (hL : 0 < w.L) (hu : 4*w.L ≤ U) (he : 0 ≤ E₀) :
    Ends F w a Ω L c x U E₀ α := by
  intro d _ R hr t ht e J hj hc i
  have hp : 0 < R := (mul_pos (by norm_num : (0:ℝ) < 4) hL).trans_le (hu.trans hr)
  rw [Endpoint.read,Finset.sum_eq_zero,abs_zero]
  · exact mul_nonneg he (rpow_nonneg hp.le _)
  intro z _
  by_cases hz : J z = 0
  · rw [hz,zero_mul,zero_mul]
  simp only [Source.Insertion.coefficient,cut_zero hL ((hu.trans hr).trans (hc z hz)),
    mul_zero,zero_mul]

theorem Ends.marked (h : Ends F w a Ω L c x U E₀ α) (hd : Accept w L c x d)
    (hj : Bound F e J) (i : Fin 3) :
    Endpoint.Tails F w a (F.source (cut w.f) Ω) Ω (input w d) e J i U E₀ α := by
  intro R hr t ht
  refine h d hd R hr t ht e _ ?_ ?_ i
  · intro z
    rw [Trim.late]
    split
    · exact hj z
    rw [abs_zero]
    exact (abs_nonneg _).trans (hj z)
  intro z hz
  unfold Trim.late at hz
  split at hz
  · exact le_of_lt (by assumption)
  contradiction

theorem Ends.ordinary (h : Ends F w a Ω L c x U E₀ α) (hd : Accept w L c x d)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    Trial.Tails F w a (F.source (cut w.f) Ω) Ω (input w d) J i U E₀ α := by
  have h₁ : Bound F (false,false) J := fun z =>
    hj.elim (fun he => he.bound _) (fun he => (he z).trans (min_le_left ..))
  intro R hr t ht
  simpa only [reading,Source.Cloud.pair_leg,Endpoint.read,Endpoint.pair,
    Endpoint.sensor,Bool.false_eq_true,ite_false,Source.Expansion.actual] using
    h.marked hd h₁ i R hr t ht

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
