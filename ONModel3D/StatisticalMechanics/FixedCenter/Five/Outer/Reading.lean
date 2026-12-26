module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Identity

/-! Match each of the two twisted readings to its conditional law. -/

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
variable {U : (V → ℝ) → ℝ}

abbrev ρ := localRatio (N := N) P.a P.b P.u P.v P.J 0 P.s
abbrev τ := localRatio (N := N) P.c P.d P.u P.v P.J 0 P.s
abbrev radius (η : V → Spin N) := fun i => planar P.a P.b (η i)

theorem change (η : V → Spin N) (hd : Box (P.total η))
    (hf : Weight (P.total η) (f (P.total η)))
    (hm : mass (P.total η) (f (P.total η)) = mass (P.total η) (P.positive (P.total η)))
    (hc : Continuous U) :
    P.w η * avg (P.total η) (f (P.total η)) U =
      ∫ q, Real.exp (P.out η) * f (P.total η) (x (P.total η) q) * U (x (P.total η) q) := by
  rw [avg,hf.integral hd hc.continuousOn]
  change Real.exp (P.out η) * mass (P.total η) (P.positive (P.total η)) * _ = _
  rw [← hm,mul_assoc,mul_div_cancel₀ _ (hf.mass_pos hd).ne',← integral_const_mul]
  simp only [mul_assoc]

theorem left_read (hc : Continuous U) :
    ∫ η, P.ρ η * U (P.radius η) * Real.exp (P.H η) ∂prior V N =
      ∫ η, P.w η * avg (P.total η) (P.positive (P.total η)) U ∂prior V N := by
  rw [Moderate.Coupling.integral_first P.u P.v P.J P.axes P.s hc.continuousOn]
  apply integral_congr_ae
  filter_upwards [Moment.ae_box P.axes] with η hd
  rw [P.change (f := P.positive) η hd (plus_weight P.u P.v P.ferro _ _) rfl hc,shareMean]
  apply integral_congr_ae
  filter_upwards with q
  rw [P.share_eq,positive,plus]
  simp only [mul_assoc]
  rfl

theorem right_read (hc : Continuous U) :
    ∫ η, P.τ η * U (P.radius η) * Real.exp (P.H η) ∂prior V N =
      ∫ η, P.w η * avg (P.total η) (P.negative (P.total η)) U ∂prior V N := by
  rw [Moderate.Coupling.integral_second P.u P.v P.J P.axes P.s hc.continuousOn]
  apply integral_congr_ae
  filter_upwards [Moment.ae_box P.axes] with η hd
  rw [P.change (f := P.negative) η hd (minus_weight P.u P.v P.ferro _ _)
    (mass_minus P.u P.v P.ferro _ _) hc,shareMean]
  apply integral_congr_ae
  filter_upwards with q
  rw [P.share_eq,negative,minus,plus,base_flip,← x_flip]
  simp only [mul_assoc]
  rfl

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
