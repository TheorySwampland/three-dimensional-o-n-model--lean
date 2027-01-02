module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Count precisely the number of factors remaining after the last retained column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near

open Filter Finset PowerSeries WordJet TreeJet Real
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {H K E : ℝ}

variable (h : Route S d n) (ho : Price S d (h.panel n) O K H)
include ho

theorem arm (hn : n ≤ d.m) (hi : i < n) (a : κ) :
    testNorm d.k d.r (S.arm O i n a) ≤ (H*d.ξ+K)*d.B^(n-i) := by
  obtain ⟨f,hf,hb⟩ := (h.stage i hi).seed a
  obtain ⟨g,hg,_⟩ := h.run hf hb hi (by omega)
  have he : 1+(n-(i+1)) = n-i := by omega
  rw [he] at hg
  exact ho.tracked (by omega) hg

theorem bridge (hn : n ≤ d.m) (hi : i < n) (b : κ) :
    testNorm d.k d.r (S.bridge O i n b) ≤
      Fintype.card κ * (((H*d.ξ+K)*d.B^(n-i))*5) := by
  rw [System.bridge,← nsmul_eq_mul,← card_univ,← sum_const]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun a _ => (map_mul_le_mul ..).trans ?_)
  have hx := arm h ho hn hi a
  exact mul_le_mul hx ((h.stage i hi).inverse a b) (apply_nonneg ..) ((apply_nonneg ..).trans hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near
end
