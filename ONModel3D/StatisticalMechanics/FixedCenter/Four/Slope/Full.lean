module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Node
import Mathlib.Tactic

/-! Both comparisons on every mesh node, including the origin, with the
rotation applied after resampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a v : E → ℝ}

theorem full (θ : ℝ) (h : Resample.Valid G v (2*n) (Ito.size b n) C R)
    (w : Difference.Window b (2*C) R) (ha : ∀ e, |a e| ≤ 1)
    (he : Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) B)
    (hkm : k ≤ 2*n) :
    Integrable (fun ω => G.gain a (Ito.time b n k) (now ω k)) ((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ)) ∧
    (∫ ω, G.gain a (Ito.time b n k) (now ω k) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      Tilted.gain G a + B ∧
    (∫ ω, G.gain a (Ito.time b n k) (now ω k) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      (∫ ω, Real.log (Tilted.original G a ω.1.1) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) + B := by
  have := Excess.mapped_probability θ h K
  have hn : 0 < n := by
    have hp := h.size
    by_contra! he
    simp [Ito.size,Nat.eq_zero_of_le_zero he] at hp
  have hm : ((2*n:ℕ):ℝ)*Ito.size b n ≤ b := (Ito.time_last b hn).le
  exact upper_all w h.size hm h.short ha (Excess.mapped_support θ h K) (entropy θ he) hkm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
