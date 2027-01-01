module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform approximation for each active site, with both apertures and the truncation allowed to vary. -/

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


open Variation (Power)
open Source.Expansion (counter magnetic)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open Filter

variable {ν : Construction.Mesh.Grid.Law}


variable {n : ℕ}

theorem small (hσ : 65 ≤ (n:ℝ)*(Y.σ/2)) (hp : Power R 2 b⁻¹) (hb : 0 < b) :
    (R^n)⁻¹ ∈ Ioc (0:ℝ) b := by
  have hr := zero_lt_one.trans_le hp.one
  have hn : 2 ≤ n := by
    by_contra! h
    have hi : (n:ℝ) < 2 := by exact_mod_cast h
    have he := mul_le_mul_of_nonneg_right hi.le (half_pos Y.holder.1).le
    linarith only [he,hσ,Y.reserve,Y.small.2]
  refine ⟨by positivity,?_⟩
  rw [inv_le_comm₀ (by positivity) hb]
  exact hp.bound.trans (pow_le_pow_right₀ hp.one hn)

theorem site (h : Packet F Y w M a q p C l) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : SourceData f g B H) (hs : Length F w ω M p R)
    (hz : Trim.useAt F w i R⁻¹ R z)
    (he : Envelope F (schedule Y hB hH (C*R^12) (F.mass f)) f g K)
    (hK : K ≤ R) (hr : Budget Y C H R) (hσ : 65 ≤ (n:ℝ)*(Y.σ/2)) :
    Trim.Approx (R^((53+14*n:ℕ):ℝ)) (R^(-(8:ℝ))) (Trim.curve F w a f ω g z) := by
  have hd := run h hB hH hf hs hz he
  let T := schedule Y hB hH (C*R^12) (F.mass f)
  have hn : Power R 1 T.N := Power.base hr.base Y.separate.pos.le hr.separate
  have hu := Power.base hr.base he.nonneg hK
  have hb : 0 < hole F Y z := hd.line.ready.positive.trans_le
    (hd.line.left.1.trans hd.line.left.2)

  have hi : Power R 2 (hole F Y z)⁻¹ := hr.inverse rfl hz.2.1.le
  have hh : Power R 16 T.high := hr.high h.budget hB hH
  have hl : Power R 16 T.full := hr.full h.budget hB hH
  have hc : Power R 16 T.fee := hr.fee_cost h.budget hB hH
  exact (hd.approx (small hσ hi hb)).mono (amount_le hu hn hh hl hb hi)
    (loss_le hu hn hc hl hb hi hσ)

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
