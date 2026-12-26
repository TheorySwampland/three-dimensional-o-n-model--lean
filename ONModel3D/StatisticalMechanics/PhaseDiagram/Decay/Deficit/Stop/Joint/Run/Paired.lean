module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Pair

/-! Choice of the paired drift constant and the number of reports, uniformly over the kept protocols. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

open Filter
open Joint (radius pairRadius reserve thickness startGain)
open Joint.Control (shrink initialCost)
variable {κ b c : ℝ} {n H : ℕ}

theorem paired (hA : 1 ≤ A) (hC : 1 ≤ C) (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6)
    (hb : 0 < b) (hp : 100 ≤ p*δ) (H : ℕ) :
    ∃ Z ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ R J : ℕ,
      ∀ᶠ m : ℕ in atTop, PairAt (atScale κ b δ n H) A C p δ Z (firstOrder κ n) J R m := by
  obtain ⟨D,Z,hD,_,h⟩ := Joint.insert_cost hA hC
  refine ⟨max 1 Z,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop 1,priced hκ hκ' b H (zero_le_one.trans hD),
    price_energy hκ hb δ H zero_le_one] with n hn h₁ h₂ R J
  let r := atScale κ b δ n H
  obtain ⟨X,hX,hz⟩ := h R J (Joint.pair_pos κ hn)
  have ha : 0 < r.a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  filter_upwards [mixed_small R r ha X δ hX,eventually_ge_atTop 1] with m h₃ hm
  intro N i j ν K s w τ D' I _ P 𝒯 g F E U S act hT hw B hB hl
  have h₄ : K ≤ (2*R+1)^3*m := U.length.trans_le (Nat.mul_le_mul_right _ Slice.site_count)
  have h₅ : D * Lift.price E.board.Λ * r.a ≤ r.y := h₁.1
  have h₆ : Lift.price E.board.Λ * r.E ≤ r.a := h₂.1
  have h₇ : √(1/(m:ℝ)) ≤ 1 := Real.sqrt_le_one.mpr
    (div_le_one (by positivity) |>.mpr (by exact_mod_cast hm))
  obtain ⟨h₈,h₉⟩ := hz (S := S) (v := P.keepDrift (signal i j _) (g K))
    (g := One.rate P (unit i j ν R)) (act := act) (Λ := E.board.Λ) rfl rfl U.layout
    U.moment hp hB.bound ha.le (h₅.trans U.fit.small) U.fit.energy h₆ U.count hm hB.budget
    (U.scalar S).hv (U.scalar S).signal (U.scalar S).raw
    (One.scaled_le E.two E.ne U.scale) hw U.raw_le (Real.sqrt_nonneg _) h₇
    (h₃ K h₄) hT hB.majorants (U.low hB hl)
  have hB' := zero_le_one.trans hB.bound
  exact ⟨fun I I' => (h₈ I I').mono hB' h₅,fun hG =>
    Run.drift_mono (E := E) (h₉ hG) hB' h₅ (le_max_right 1 Z)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
