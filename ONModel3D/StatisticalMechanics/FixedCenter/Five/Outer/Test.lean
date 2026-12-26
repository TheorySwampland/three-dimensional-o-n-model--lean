module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Entropy

/-! Read simultaneous scalar fields on the two planar squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


def test (g : (V → ℝ) → (V → ℝ) → ℝ) (a : ℝ) (d w : V → ℝ) :=
  P.common d w * Real.exp (a * g d w)

theorem test_cont (hg : Continuous (Function.uncurry g)) (a : ℝ) :
    Continuous (Function.uncurry (P.test g a)) :=
  P.common_cont.mul (continuous_const.mul hg).rexp

theorem test_pos (g : (V → ℝ) → (V → ℝ) → ℝ) (a : ℝ) (d w) : 0 < P.test g a d w :=
  mul_pos (P.common_pos _ _) (Real.exp_pos _)

theorem test_weight (hg : Continuous (Function.uncurry g)) (a : ℝ) (d : V → ℝ) :
    Weight d (P.test g a d) :=
  ⟨(P.test_cont hg a).comp (continuous_const.prodMk continuous_id),fun w _ => P.test_pos g a d w⟩

variable {Φ : Spin N → ℝ}

open Moderate.Coupling (mix)

theorem pressure_test (a : ℝ) (hΦ : Continuous Φ)
    (he : ∀ (η : V → Spin N) (q : V → I) (z : (V → Circle) × (V → Circle)),
      ∑ i, Φ (mix P.axes (η,q,z) i) = g (P.total η) (x (P.total η) q)) :
    P.pressure (P.test g a) =
      Real.log (mean P.H fun η => Real.exp (a * ∑ i, Φ (η i))) := by
  rw [pressure,LeeYang.mean]
  congr 2
  have hc : Continuous fun η : V → Spin N => Real.exp (a * ∑ i, Φ (η i)) := by fun_prop
  rw [Moderate.Coupling.integral_reading P.axes hc
    (r := fun η q => Real.exp (a * g (P.total η) (x (P.total η) q)))
    (by intro η q z; rw [he])]
  apply integral_congr_ae
  filter_upwards with η
  rw [lift,Split.mass,← integral_const_mul,shareMean]
  apply integral_congr_ae
  filter_upwards with q
  rw [P.share_eq,test,mul_assoc]

open Moderate.Coupling (planar_share_first planar_share_second)

omit [Fintype V] [Fintype E] in
theorem mix_eq (η : V → Spin N) (q : V → I) (z : (V → Circle) × (V → Circle)) (i : V) :
    planar P.a P.b (mix P.axes (η,q,z) i) = x (P.total η) q i ∧
      planar P.c P.d (mix P.axes (η,q,z) i) = (P.total η - x (P.total η) q) i := by
  refine ⟨planar_share_first P.axes _ _,?_⟩
  rw [← x_flip]
  exact planar_share_second P.axes _ _

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
