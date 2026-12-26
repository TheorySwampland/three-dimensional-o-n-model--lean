module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Average

/-! The unnormalized exterior weight and the spin partition function. -/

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


open Moderate.Coupling (complement first)

theorem share_eq (η : V → Spin N) (q : V → I) :
    shareWeight P.u P.v P.J P.a P.b P.c P.d η q =
      Real.exp (P.out η) * P.common (P.total η) (x (P.total η) q) := by
  change _ = _ * (Moderate.Coupling.tableSum P.u P.v P.J (x (P.total η) q) *
    Moderate.Coupling.tableSum P.u P.v P.J (P.total η - x (P.total η) q))
  rw [← x_flip]
  rfl

theorem Z_eq :
    P.Z = ∫ η, localRatio P.a P.b P.u P.v P.J 0 P.s η * Real.exp (P.H η) ∂prior V N := by
  rw [Moderate.Coupling.integral_ratio P.u P.v P.J P.axes]
  unfold Z
  apply integral_congr_ae
  filter_upwards with η
  change Real.exp (P.out η) * (∫ q, P.positive (P.total η) (x (P.total η) q)) =
    shareMean _ _ _ _ _ _ _ _ _
  rw [← integral_const_mul,shareMean]
  apply integral_congr_ae
  filter_upwards with q
  rw [P.share_eq,positive,plus,← mul_assoc]
  rfl

def lift (f : (V → ℝ) → (V → ℝ) → ℝ) (η) :=
  Real.exp (P.out η) * mass (P.total η) (f (P.total η))

theorem lift_cont (hf : Continuous (Function.uncurry f)) : Continuous (P.lift f) :=
  P.out_cont.rexp.mul ((mass_cont hf).comp P.total_cont)

theorem lift_pos (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) (η) :
    0 < P.lift f η := mul_pos (Real.exp_pos _) (mass_strict hf hp _)

theorem common_eq :
    ∫ η, P.lift P.common η ∂prior V N = partition P.H := by
  rw [Moderate.Coupling.integral_one P.u P.v P.J P.axes]
  apply integral_congr_ae
  filter_upwards with η
  rw [lift,Split.mass,← integral_const_mul,shareMean]
  simp only [P.share_eq,mul_one]

theorem between (f : (V → ℝ) → (V → ℝ) → ℝ) (h : ∀ d w, P.common d w ≤ f d w)
    (hf : Continuous (Function.uncurry f)) :
    partition P.H ≤ ∫ η, P.lift f η ∂prior V N := by
  rw [← P.common_eq]
  apply integral_mono ((P.lift_cont P.common_cont).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((P.lift_cont hf).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro η
  let d := P.total η
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hc : Continuous (fun q => (d,x d q)) := continuous_const.prodMk (x_cont d)
  exact integral_mono ((P.common_cont.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => h _ _)

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
