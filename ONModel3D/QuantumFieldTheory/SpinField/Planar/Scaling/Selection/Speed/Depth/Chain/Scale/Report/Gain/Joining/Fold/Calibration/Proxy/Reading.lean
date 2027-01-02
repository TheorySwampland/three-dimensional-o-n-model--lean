module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Geometric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the least support for each observable on every volume, then undo the real price without changing that support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Normalize (total total_regular)

open Translation.Packet (scaled)
variable {T : ℕ → Tilt A} {x : MarkedTable A}
    {D : ℕ → ℂ → Finset Site → ℂ} {i K N' : ℕ} {γ E : ℝ}

def reading (T : ℕ → Tilt A) (D : ℕ → ℂ → Finset Site → ℂ) (x : MarkedTable A)
    (N : ℕ) (F : Test A) :=
  value (T N) (D N) (x N (least F) F)

def Scales (x : MarkedTable A) :=
  ∀ N M F (B ρ : ℝ) (a : ℕ) t X,
    x N M (Translation.Packet.scaled B ρ a F) t X = (Translation.Packet.price B ρ a:ℂ)⁻¹ * x N M F t X

theorem Scales.recover (h : Scales x) (T : ℕ → Tilt A) (D : ℕ → ℂ → Finset Site → ℂ)
    (N : ℕ) (F : Test A) (B ρ : ℝ) (a : ℕ) :
    reading T D x N F = fun t => (Translation.Packet.price B ρ a:ℂ) *
      value (T N) (D N) (x N (least F) (Translation.Packet.scaled B ρ a F)) t := by
  funext t
  have hp : (Translation.Packet.price B ρ a:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  unfold Scales at h
  simp only [reading,value,total,h,← mul_sum,← mul_div_assoc,mul_inv_cancel_left₀ hp]

theorem Scales.recover_error (h : Scales x) (hg : 0 < γ) (hb : B*ρ ≤ γ/2)
    (he : 0 ≤ E) (hn : n+1 ≤ N)
    (hclose : |jet (value (T N) (D N) (x N (least F) (Translation.Packet.scaled B ρ n F))) i -
      jet (value (T N') (D N') (x N' (least F) (Translation.Packet.scaled B ρ n F))) i| ≤ E*exp (-γ*N)) :
    |jet (reading T D x N F) i - jet (reading T D x N' F) i| ≤ E*exp (-(γ/2)*N) := by
  rw [h.recover T D N F B ρ n,h.recover T D N' F B ρ n,jet_const,jet_const,
    ← mul_sub,abs_mul,Translation.Packet.price,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hclose (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ he
  rw [Real.exp_le_exp]
  have hl : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
  linarith only [mul_le_mul hb hl (by positivity) (half_pos hg).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
