module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Trial
import Mathlib.Tactic.Positivity

/-! The rectangle lower comparison and the matching upper contact
bound saturate the same disk and all marked plateau experiments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Source

open Filter Real MeasureTheory
open Equator.Loop.Time.Lower Equator.Loop.Time.Lower.Scale
open Equator.Rigid.Special.Axis.MagneticNet
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Table
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open UniqueCFT.Entropy.Pulse.SharedRows
open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} (q : Surface.Source G)

theorem saturated (h : ∀ᵐ s : ℝ, ∃ z, Balance (Scale.ground G s) z) :
    ∀ᵐ s : ℝ, OpeningRate (Scale.ground G s) 1 ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1/8 ∧
      ∀ m : ℕ, Nonempty (Marked (Scale.kinematics q.motion s).system 1 (plateau b m)) := by
  filter_upwards [h,Scale.radii q.outer] with s hs hg
  obtain ⟨z,hz⟩ := hs
  obtain ⟨Z,hZ,hb⟩ := (q.costs s).price
  have hn := Scale.straight q.unit q.planar q.rigid (q.circles _ (exp_pos s))
  have hlaw := hn.armLaw q.unit hz.nonneg hz.contact
  have hf : FiniteContact (Scale.units G.net s) G.vacuum 1 :=
    ⟨FiniteArm.Law.of_armLaw hlaw,fun _ _ ha hb => hz.contact.finite ha hb⟩
  have w := q.windows s
  have hslope := Ray.slope_eq (z := z) (N := G.net) (Ω := G.vacuum) (s := s)
    (α := 1/128) (by constructor <;> norm_num)
    (mul_nonneg Pressure.Budget.weight_pos.le hZ) hlaw
    fun n hh _ => Scale.trial hh hf fun _ _ =>
      hz.step w (q.rail s) (by norm_num) hZ hb hf (hg n) _
  let v := UniqueCFT.Entropy.PulseWord.Algebra.vacuum w.unit
  let d := w.schedule v (q.rail s)
  have hquote := w.fixed_quote v d hZ hb
  have hline : Short.Line d v z := Ray.short_line hquote (hz.line w d v hquote)
  have hbudget := Ray.short_budget w v d hZ hb
  have htest (n : ℕ) (hn : 0 < n) (j : ℕ) : Tile.Tested d v (speed one_pos hn j) :=
    Ray.unit_tested w (q.rail s) hf hz.contact hZ hb _ (by
      rw [show step j = (1/2:ℝ)^j from (one_div_pow 2 j).symm]
      exact hg j) (margin one_pos hn)
  exact ⟨opening_of_budget (Pressure.Budget.reflection (Scale.kinematics q.motion s)) one_pos
      hlaw hslope hbudget hline htest (Ray.constant_tests w),
    marked_of_budget (Scale.kinematics q.motion s) (Scale.cutData q.cut s) (q.rail s) one_pos
      hlaw hslope hbudget hline htest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Source
