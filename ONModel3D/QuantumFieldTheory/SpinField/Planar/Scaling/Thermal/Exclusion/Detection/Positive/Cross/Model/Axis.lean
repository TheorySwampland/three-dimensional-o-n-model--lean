module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Field

/-! The unit disk identity propagates to every radial reading,
including arbitrary superpositions of energies. It is imposed only
at time one on the undilated vacuum vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model

open Filter Function
open Selection.Threshold (Fiber level)
open Mixing (RegularHeat multiplier Resolution Advances)
open Delete.Exterior (Motion System)
open Cross.Ratio (step frame)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : Resolution P}
  {w : P.E} {a t b : ℝ} {J : ℕ} (h : System A G N J b) (hn : Tendsto N l atTop)

include h hn

theorem successor (ht : 0 < t) (x : Resolution P) (k : ℕ) :
    step G t (G.terminal t (x.state k)) = G.terminal (2*t) (x.state (k+1)) := by
  have hs := (step G t).hasSum ((G.terminal t).hasSum (x.expansion k))
  refine hs.unique ?_
  have he (e : ℝ) :
      step G t (G.terminal t (multiplier k e • x.mode e)) =
        G.terminal (2*t) (multiplier (k+1) e • x.mode e) := by
    rw [Ratio.radial h hn ht ((level P.heat e).smul_mem _ (x.eigen e)),smul_smul]
    rw [multiplier,multiplier,multiplier,pow_one,pow_succ',
      Real.mul_rpow (by norm_num) (by positivity)]
  simpa only [he] using (G.terminal (2*t)).hasSum (x.expansion (k+1))

variable (hh : RegularHeat P)
include hh

theorem dyadic (hw : G.H w = G.terminal 1 (x.state 0)) (k : ℕ) :
    step G ((2:ℝ)^k) w = G.terminal ((2:ℝ)^k) (x.state k) := by
  induction k with
  | zero => rw [pow_zero,Ratio.one,hw]
  | succ k ih =>
    rw [pow_succ',two_mul,Ratio.add h hn hh (by positivity) (by positivity),ih,
      successor h hn (by positivity),two_mul]

theorem physical (ha : 0 < a) (hw : G.H w = G.terminal 1 (x.state 0)) (k : ℕ) :
    Advances A A (clock N a k) (G.L a w) (G.terminal (time a k) (x.state (k+3))) := by
  have he : step G (time a k) (G.L a w) = G.terminal (time a k) (x.state (k+3)) := by
    rw [time,mul_comm,Ratio.covariant G ha (by positivity),dyadic h hn hh hw,
      Ratio.shift _ ha (by positivity)]
  rw [← he]
  exact Ratio.transfer h hn hh (time_pos ha k) (clock_limit hn ha k) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model
end
