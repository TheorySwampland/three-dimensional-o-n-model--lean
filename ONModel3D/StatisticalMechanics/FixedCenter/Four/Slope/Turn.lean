module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Upper
import Mathlib.Tactic

/-! The square comparison, entropy and snapshot tests are unchanged in
cost by any fixed simultaneous rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a v : E → ℝ}

theorem entropy (θ : ℝ) (he : Shift.Entropy (Resample.law G v m Δ C K R) (G.law m Δ) B) :
    Shift.Entropy ((Resample.law G v m Δ C K R).map (Rotation.world G θ)) (G.law m Δ) B :=
  Balance.entropy_map he (Rotation.world_preserving G θ m Δ)

theorem square (θ : ℝ) (h : Resample.Valid G v (2*n) (Ito.size b n) C R) (hd : Fill.Degree G) (K : ℝ) :
    Balance.Square G b (Reload.factor G C (Tilted.gain G (fun e => 2*v e))) ((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ)) := by
  have hq : Balance.Square G b (Reload.factor G C (Tilted.gain G (fun e => 2*v e)))
      (Resample.law G v (2*n) (Ito.size b n) C K R) :=
    fun {_} hm hi => h.square hd K hm hi
  exact fun {_} hm hi => hq.map (Rotation.world_preserving G θ _ _) hm hi

theorem grid (θ : ℝ) (h : Resample.Valid G v (2*n) (Ito.size b n) C R)
    (w : Difference.Window b (2*C) R) (ha : ∀ e, |a e| ≤ 1)
    (he : Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) B)
    (hk : 0 < k) (hkm : k ≤ 2*n) :
    Integrable (fun ω => G.gain a (Ito.time b n k) (now ω k)) ((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ)) ∧
    (∫ ω, G.gain a (Ito.time b n k) (now ω k) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      Tilted.gain G a + B ∧
    (∫ ω, G.gain a (Ito.time b n k) (now ω k) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      (∫ ω, Real.log (Tilted.original G a ω.1.1) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) + B := by
  have := Excess.mapped_probability θ h K
  have hn : 0 < n := by omega
  have hm : ((2*n:ℕ):ℝ)*Ito.size b n ≤ b := (Ito.time_last b hn).le
  exact upper w h.size hm h.short ha (Excess.mapped_support θ h K) (entropy θ he) hk hkm

theorem gain_le (θ : ℝ) (h : Resample.Valid G v (2*n) (Ito.size b n) C R)
    (w : Difference.Window b (2*C) R) (ha : ∀ e, |a e| ≤ 1)
    (he : Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) B)
    (hk : 0 < k) (hkm : k ≤ 2*n) :
    (∫ ω, G.gain a (Ito.time b n k) (now ω k) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      Tilted.gain G a + B :=
  (grid θ h w ha he hk hkm).2.1

theorem reduced_le (θ : ℝ) (h : Resample.Valid G v (2*n) (Ito.size b n) C R)
    (w : Difference.Window b (2*C) R) (ha : ∀ e, |a e| ≤ 1)
    (he : Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) B)
    (hk : 0 < k) (hkm : k ≤ 2*n) :
    (∫ ω, G.gain a (Ito.time b n k) (now ω k) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      (∫ ω, Real.log (Tilted.original G a ω.1.1) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) + B :=
  (grid θ h w ha he hk hkm).2.2

theorem half_le (θ : ℝ) (h : Resample.Valid G v (2*n) (Ito.size b n) C R)
    (w : Difference.Window b (2*C) R) (ha : ∀ e, |a e| ≤ 1)
    (he : Shift.Entropy (Resample.law G v (2*n) (Ito.size b n) C K R)
      (G.law (2*n) (Ito.size b n)) B)
    (hn : 0 < n) :
    (∫ ω, G.gain a (b/2) (now ω n) ∂((Resample.law G v (2*n) (Ito.size b n) C K R).map (Rotation.world G θ))) ≤
      Tilted.gain G a + B := by
  simpa only [Ito.time_first b hn] using gain_le θ h w ha he hn (show n ≤ 2*n by omega)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
