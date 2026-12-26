module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Law
import Mathlib.Tactic

/-! Resolve the resampled law by the conserved terminal currents and the
marked set. Every component uses the same positive normalizing constant. -/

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

abbrev Pair (N : ℕ+) (V E : Type) (m : ℕ) :=
  World N V E m × World N V E m

abbrev Mark (E : Type) := Flow (Side E) × Finset E

def share (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ) (z : Mark E) (p : Pair N V E m) : ℝ :=
  Label.density G Δ C K R t z.1 z.2 p.1 p.2 / Tilted.mass G t

def component [DecidableEq V] (G : Graph N V E) (t : E → ℝ) (m : ℕ) (Δ C K R : ℝ)
    (z : Mark E) : Measure (World N V E m) :=
  (((G.law m Δ).prod (Fill.freshWorld G m Δ)).withDensity
    (fun p => ENNReal.ofReal (share G t Δ C K R z p))).map
      (Function.uncurry (Fill.replaceWorld G z.2))

theorem measurable_share (G : Graph N V E) (t : E → ℝ) (m : ℕ) (Δ C K R : ℝ) (z : Mark E) :
    Measurable (share (m := m) G t Δ C K R z) :=
  (Label.measurable_density G Δ C K R t z.1 z.2).div_const _

theorem share_nonneg (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (C K R : ℝ)
    (z : Mark E) (p : Pair N V E m) : 0 ≤ share G t Δ C K R z p :=
  div_nonneg (Label.density_nonneg G hΔ C K R t z.1 z.2 p.1 p.2) (Tilted.mass_pos G t).le

theorem hasSum_share (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (C K R : ℝ)
    (I : Finset E) (p : Pair N V E m) :
    HasSum (fun n => share G t Δ C K R (n,I) p)
      (Tilted.density G t Δ p.1 * Resample.select G t Δ C K R p.1 I *
        Fill.worldWeight G Δ C R I p.2) := by
  refine (((Resample.hasSum_select G t C K R hΔ p.1 I).mul_left _).mul_right _).congr_fun ?_
  intro n
  simp only [share,Label.density,Tilted.density,Resample.arrow]
  have hh := Tilted.weight_pos G t hΔ p.1
  have hm := Tilted.mass_pos G t
  field_simp

theorem tsum_share (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (C K R : ℝ)
    (I : Finset E) (p : Pair N V E m) :
    (∑' n, ENNReal.ofReal (share G t Δ C K R (n,I) p)) =
      ENNReal.ofReal (Tilted.density G t Δ p.1 * Resample.select G t Δ C K R p.1 I) *
        ENNReal.ofReal (Fill.worldWeight G Δ C R I p.2) := by
  have hs := hasSum_share G t hΔ C K R I p
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => share_nonneg G t hΔ C K R (n,I) p)
      hs.summable,hs.tsum_eq,ENNReal.ofReal_mul]
  exact mul_nonneg (Tilted.density_pos G t hΔ _).le
    ((Resample.plan G t C K R hΔ m).nonneg _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate
end
