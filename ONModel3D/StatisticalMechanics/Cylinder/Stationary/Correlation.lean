module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Moment
import Mathlib.Tactic.Ring

/-! An operator moment is precisely the two-layer correlation under the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem raw_moment (β : ℝ) (hm : 0 < m) (f : C(Layer N L, ℝ)) :
    Charge.moment (Vacuum.law N L) (Charge.op (Vacuum.law N L) (Vacuum.K N L β))
      (weighted β f) m =
      ∫ x, ∫ y, wave N L β x * f x *
        ((Spectral.power N L β m (x,y)).re * (wave N L β y * f y))
          ∂Vacuum.law N L ∂Vacuum.law N L := by
  let J (x y : Layer N L) := wave N L β x * f x *
    ((Spectral.power N L β m (x,y)).re * (wave N L β y * f y))
  have he : Charge.dot (Vacuum.law N L) (weighted β f)
      ((Charge.op (Vacuum.law N L) (Vacuum.K N L β) ^ m) (weighted β f)) =
      ((∫ x, ∫ y, J x y ∂Vacuum.law N L ∂Vacuum.law N L : ℝ) : ℂ) := by
    rw [Charge.dot, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [op_power β hm, ← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [J, weighted, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
      power_real]
  rw [Charge.moment, he, Complex.ofReal_re]

theorem moment_pair (β : ℝ) (hm : 0 < m) (f : C(Layer N L, ℝ)) :
    moment β f m = ∫ z, f z.1 * f z.2 ∂pair N L β m := by
  have hi : Integrable (fun z => P N L β m z.1 z.2 * (f z.1 * f z.2))
      ((law N L β).prod (law N L β)) := Charge.integrable_of_continuous _
    ((continuous_P N L β m).mul ((f.continuous.comp continuous_fst).mul
      (f.continuous.comp continuous_snd)))
  rw [moment, raw_moment β hm, integral_pair, integral_prod _ hi,
    integral_law_real, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_law_real, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← P_eq, div_eq_iff (pow_pos (Vacuum.lead_pos N L β) m).ne']
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
