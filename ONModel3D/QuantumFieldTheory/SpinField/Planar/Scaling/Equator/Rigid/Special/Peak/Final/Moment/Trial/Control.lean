module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Resources
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolate at every retained visit, combining the two physical tails with the middle approximation. -/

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

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


variable {U E α : ℝ} {n : ℕ} {c : Point 2}

theorem control (h : Packet F Y w M a q p C l) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hu : Resources Y C H D E K U) (hn : 65 ≤ (n:ℝ)*(Y.σ/2)) (hα : 0 < α)
    (he : F.NearExchange Y M a w.v D p)
    (hf : SourceData f g B H) (hs : ∀ R ≥ U, Length F w ω M p R)
    (hh : ∀ R ≥ U, Envelope F (schedule Y hB hH (C*R^12) (F.mass f)) f g K)
    (hj : Suitable F 1 c J)
    (hl : Tails F w a f ω g J i U E α) :
    let N : ℝ := (53+14*n:ℕ)
    Controlled (50000*(U^32)^(N+4)) ((N+4)/min Y.η α) (weighted F w a f ω J i g) := by
  intro N
  have hU := hu.inner.one
  have hC := hU.trans hu.threshold
  have hA : ∀ z, |J z| ≤ 1 := by
    intro z
    exact hj.elim (fun h => h.bound z) (fun h => (h z).trans (min_le_left ..))
  have hη : min Y.η α ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min Y.small.1 hα,(min_le_left ..).trans (Y.small.2.trans (by norm_num))⟩
  have hN : 1 ≤ N := by unfold N; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hm := (hh U le_rfl).mass
  rw [show weighted F w a f ω J i g = Trim.total F w J i (Trim.curve F w a f ω g)
    from funext (fun _ => Trim.formula)]
  refine Trim.bound (h.depth.trans h.time) hA hC hη hN ?_ ?_ ?_
  · intro R hr z hz
    have hv := hu.threshold.trans hr
    exact site h hB hH hf (hs R hv) hz (hh R hv)
      ((by simpa only [pow_one] using hu.mass.bound : K ≤ U).trans hv) (hu.costs R hv) hn

  · intro R hr t ht
    have hv := hu.threshold.trans hr
    have hp := (show 100 ≤ U by linarith only [hu.base]).trans hv
    have hb := early h hH hf (hs U le_rfl) hU le_rfl
      (hu.regular.trans (le_self_pow₀ hU (by norm_num))) hj he hu.inner.nonneg
      hm hp (hu.margin.trans hv) ht i
    have hh' := rpow_le_rpow_of_exponent_le (hU.trans hv)
      (neg_le_neg (min_le_left Y.η α))
    exact hb.trans ((mul_le_mul_of_nonneg_right hu.inner_price
      (rpow_nonneg (zero_le_one.trans (hU.trans hv)) _)).trans
      (mul_le_mul_of_nonneg_left hh' (pow_nonneg (zero_le_one.trans hU) _)))
  intro R hr t ht
  have hv := hu.threshold.trans hr
  have hb := bound_late hl hm hv ht
  have hh' := rpow_le_rpow_of_exponent_le (hU.trans hv)
    (neg_le_neg (min_le_right Y.η α))
  exact hb.trans ((mul_le_mul_of_nonneg_right hu.outer_price
    (rpow_nonneg (zero_le_one.trans (hU.trans hv)) _)).trans
    (mul_le_mul_of_nonneg_left hh' (pow_nonneg (zero_le_one.trans hU) _)))

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
