module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Small

/-! The scalar prices fit simultaneously before choosing the record, the slab and the protocol. -/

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

theorem fits (F : Factor A C p) (hC : 1 ≤ C) (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6)
    (hδ' : δ ≤ 1/10^5) (hb : 0 < b) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fits F (atScale κ b δ n H) (firstOrder κ n) := by
  have hδ : 0 < δ := by linarith
  have hD := F.drift.positive
  filter_upwards [eventually_ge_atTop 1,margins hκ hκ' hδ' b H,
    price_energy hκ hb δ H F.shift.positive.le,
    price_extra hκ hb δ C H,cubic_margin hκ δ b C F.moment H,slope F hκ,
    priced hκ hκ' b H (by positivity : 0 ≤ 10000 * F.principal),
    priced hκ hκ' b H (by positivity : 0 ≤ 10^6 * F.principal)]
    with n hn hm he hx hc hs hp hp'
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨hC,Joint.radius_pos _ hn,Joint.radius_le hκ hn,?_,?_,?_,
    hm.1,hm.2.1,?_,hm.2.2.1,hm.2.2.2.1,?_,?_,?_,hm.2.2.2.2.1,hm.2.2.2.2.2,
    Real.sqrt_nonneg _,hx.1,he.2,hp.2.2,hp'.2.1,hc.1,hx.2,hc.2,hs.1,hs.2.1,hs.2.2⟩
  · exact Real.rpow_pos_of_pos hn' _
  · exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith)
  · exact Real.rpow_pos_of_pos hn' _
  · exact Real.rpow_pos_of_pos hn' _
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (neg_nonpos.mpr (Nat.cast_nonneg _))
  · exact Real.rpow_pos_of_pos hn' _

theorem fee_test (hκ : 0 < κ) (hn : 240 ≤ n) (hp : 20 ≤ p*κ/10^5) (hp' : 0 ≤ p) :
    3 * shrink κ n ^ p ≤ Joint.fee n / 4 := by
  have hn' : 1 ≤ n := by omega
  have h := Joint.Control.shrink_pos κ hn'
  have h₁ := Joint.Control.shrink_fee hn hp
  have h₂ := Real.rpow_le_rpow_of_exponent_ge h (Joint.Control.shrink_le hκ hn')
    (by linarith : p/2 ≤ p)
  linarith only [h₁,h₂,Joint.Control.fee_pos hn',Real.rpow_nonneg h.le p]

theorem reserve_le (κ b : ℝ) (n : ℕ) : reserve κ b n ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (by unfold Joint.depth; positivity)) zero_le_two)

theorem omega_le (hn : 1 ≤ n) (p : ℕ) :
    (atScale κ b δ n (p+10)).ω ≤ Joint.error n p := by
  dsimp only [atScale,Joint.error]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by push_cast; linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
