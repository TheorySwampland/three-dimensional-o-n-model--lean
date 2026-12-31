module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Contact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The required total volume bound follows from a geometric bound on cell locations. The encoding of nonplanar labels is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Shield.Frontier.Letter (Mesh)
open Shield.Lattice (Space packing)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {S : ℕ → Finset Site} {b C : ℝ}

theorem size_of_cubic (hb : 1 ≤ b) (hC : 0 ≤ C)
    (h : ∀ᶠ m in atTop, ((S m).card:ℝ) ≤ (C*b^m)^3) :
    ∃ B > (0:ℝ), ∀ᶠ m in atTop, ((S m).card:ℝ) + 1 ≤ B^m := by
  have he : 1 ≤ C^3+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨(C^3+1)*b^3,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with m hm hn
  rw [mul_pow,← pow_mul,Nat.mul_comm 3 m,pow_mul]
  rw [mul_pow] at hm
  have h₁ := one_le_pow₀ (one_le_pow₀ hb (n := m)) (n := 3)
  refine (add_le_add hm h₁).trans ?_
  have hh : C^3+1 ≤ (C^3+1)^m := le_self_pow₀ he (by omega)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (show 0 ≤ (b^m)^3 by positivity))
  ring

theorem size_of_grid (hb : 1 ≤ b) (hC : 0 ≤ C)
    (h : ∀ᶠ m in atTop, ∃ (G : Mesh Site) (z : Space),
      S m ⊆ G.cells ∧ ∀ i ∈ S m, dist z (G.center i) ≤ C*b^m*G.unit) :
    ∃ B > (0:ℝ), ∀ᶠ m in atTop, ((S m).card:ℝ) + 1 ≤ B^m := by
  refine size_of_cubic hb (C := 2*(1+C)) (by positivity) ?_
  filter_upwards [h] with m hm
  obtain ⟨G,z,hs,he⟩ := hm
  have hp := G.positive
  refine (packing (S m) G.center (by positivity) hp he
    (fun i hi j hj => G.spaced i (hs hi) j (hs hj))).trans ?_
  rw [mul_div_cancel_right₀ _ hp.ne']
  exact pow_le_pow_left₀ (by positivity) (by linarith only [one_le_pow₀ hb (n := m)]) _

theorem size_of_box {r : ℕ → ℕ} (hb : 1 ≤ b) (hC : 0 ≤ C)
    (h : ∀ᶠ m in atTop, S m ⊆ box (r m) ∧ (r m:ℝ) ≤ C*b^m) :
    ∃ B > (0:ℝ), ∀ᶠ m in atTop, ((S m).card:ℝ) + 1 ≤ B^m := by
  refine size_of_cubic hb (C := 2*C+1) (by positivity) ?_
  filter_upwards [h] with m hm
  refine (Nat.cast_le.mpr (Finset.card_le_card hm.1)).trans ?_
  rw [box_card]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hm.2,one_le_pow₀ hb (n := m)]) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
