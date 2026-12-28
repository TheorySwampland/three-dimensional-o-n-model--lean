module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Result

/-! The signed near-end exchange is bounded using only the ordinary
second moment of each of the two labelled far-to-near bridges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open Critical Filter NonGaussian Bridge
open StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A B)

variable {ρ F C : ℝ}

theorem average (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F) (hC : 1 ≤ C) :
    ∃ K > (0:ℝ), ∀ (β : Band) {j R : ℕ} {x x' u : Site} {V Y : Finset Site},
      8*2^j ≤ R → (R:ℝ) ≤ ‖x‖ → (R:ℝ) ≤ ‖x'‖ →
      V ⊆ box (2^j/4) → Y ⊆ box (2^j/4) →
      Charge.Regular (B (XY.freeState β)) (-ρ) F (2^j) →
      twoPoint (XY.freeState β) (x-u) ≤ C * A (XY.freeState β) R →
      twoPoint (XY.freeState β) (x'-u) ≤ C * A (XY.freeState β) R →
      (∑ v ∈ V, ∑ y ∈ Y, excess (XY.freeState β) x x' u v y) ≤
        Real.sqrt ((∑ v ∈ V, fourPoint (XY.freeState β) x x' u v) *
          ((V.card:ℝ) * K * A (XY.freeState β) R ^ 2 *
            (((2:ℝ)^j)^3 * B (XY.freeState β) (2^j))^2)) := by
  obtain ⟨K,hK,ht⟩ := Visit.second hρ hρ' hF
  have hc := zero_lt_one.trans_le hC
  refine ⟨2*C*K,by positivity,?_⟩
  intro β j R x x' u V Y hr hx hx' hv hy hreg h₀ h₁
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  exact timed_scale β hy hR hC hK h₀ h₁
    (fun _ h => ht β hr hx (hv h) hreg) (fun _ h => ht β hr hx' (hv h) hreg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
