module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Orbit

/-! For a single positive preparation the real Gibbs observations
already force invariance under every internal rotation at the unit
ground test, and under a quarter turn at all observation distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter StatisticalMechanics
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (RegularHeat Order SimpleBottom)
open Delete.Exterior (System Motion Near limits SourceField PointField)
open LayerBridge.Twist (quarter)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : Fiber} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {χ ψ : P.Charge} {N : ι → ℕ} {J : ℕ} {B : ℝ}
  {Q : ℝ × ℕ × ι → Wall.Pair} {K : Family N Axial.width}
  (h : System A G N J B) (ht : Current.BoundedTwist)
  (hn : Tendsto N l atTop) (hh : RegularHeat P) (hc : G.Charge χ ψ)
  (ho : Order P χ) (hs : SimpleBottom P χ)
  (hu : terminal χ (G.terminal 1) = P.ground χ)
  (he : Near (limits l atTop) (fun z => N z.2.2) Q (P.bottom χ))

include h ht hn hh hc ho hs hu he

theorem angles
    (hf : SourceField A (G.orbit (P.bottom χ) (P.ground χ)) N Q)
    (a : Circle) : Image A a (P.ground χ) (P.ground χ) := by
  have hx : Tendsto (fun z : ℝ × ℕ × ι => dist
      (act a (A.test χ z.2.2)) (A.test χ z.2.2)) (limits l atTop) (𝓝 0) := by
    refine (tendsto_iff_ultrafilter _ _ _).mpr fun V hV => ?_
    obtain ⟨_,hw⟩ := expand h ht hn hh hc hV hf he
    exact circle (h.positive.pullback _) hc ho hs hu hw a
  intro s h₁
  obtain ⟨_,h₂⟩ := (eventually_curry_iff.mp (hx h₁)).exists
  exact (eventually_curry_iff.mp h₂).exists.choose_spec

theorem invariant
    (hk : PointField A (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) K)
    (hr : Represents l atTop Axial.width (P.bottom χ) (sample K) Q)
    (t : ℝ) (ht' : 0 < t) :
    Fixed A (G.orbit (P.bottom χ) (P.ground χ) t) := by
  have ha := angles h ht hn hh hc ho hs hu he (hk.source hr) quarter
  refine all hk hn ?_ t ht'
  rw [G.one]
  exact smul (show Fixed A (P.ground χ) from ha) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
