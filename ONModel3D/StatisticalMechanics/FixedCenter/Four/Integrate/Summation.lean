module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Transfer
import Mathlib.Tactic

/-! The two signs are summed separately. A common positive mass cancels
without a loss in the drift or in the tail coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {t : E → ℝ} {F : World N V E m → ℝ}

theorem sum_bound {ι : Type*} {f g u : ι → ℝ} {X Y Z B δ L c : ℝ}
    (hB : 0 < B) (hs : HasSum f (X * B)) (ht : HasSum g (Y * B)) (hc : HasSum u (Z * B))
    (h : ∀ z, |f z| ≤ δ * (L * g z + c * u z)) :
    |X| ≤ δ * (L * Y + c * Z) := by
  have hr := ((ht.mul_left L).add (hc.mul_left c)).mul_left δ
  have ha : |X * B| ≤ δ * (L * (Y * B) + c * (Z * B)) := by
    exact abs_le.mpr ⟨hasSum_le (fun z => (abs_le.mp (h z)).1) hr.neg hs,
      hasSum_le (fun z => (abs_le.mp (h z)).2) hs hr⟩
  rw [abs_mul, abs_of_pos hB] at ha
  exact (mul_le_mul_iff_of_pos_right hB).mp (ha.trans_eq (by ring))

variable [DecidableEq V]

def term (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ)
    (F : World N V E m → ℝ) (z : Mark E) :=
  ∫ p, F (Fill.replaceWorld G z.2 p.1 p.2) * Label.density G Δ C K R t z.1 z.2 p.1 p.2
    ∂(G.law m Δ).prod (Fill.freshWorld G m Δ)

theorem of_product (h : Resample.Valid G t m Δ C R)
    {U W : World N V E m → ℝ} {δ L c : ℝ}
    (hs : Integrable F (Resample.law G t m Δ C K R))
    (ht : Integrable U (Resample.law G t m Δ C K R))
    (hc : Integrable W (Resample.law G t m Δ C K R))
    (hp : ∀ z, |term G t Δ C K R F z| ≤
      δ * (L * term G t Δ C K R U z + c * term G t Δ C K R W z)) :
    |∫ ω, F ω ∂Resample.law G t m Δ C K R| ≤
      δ * (L * (∫ ω, U ω ∂Resample.law G t m Δ C K R) +
        c * ∫ ω, W ω ∂Resample.law G t m Δ C K R) :=
  sum_bound (Tilted.mass_pos G t) (hasSum h hs) (hasSum h ht) (hasSum h hc) hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate
end
