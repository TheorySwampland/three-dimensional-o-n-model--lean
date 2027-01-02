module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Moving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the true exterior response. The factor coming from the enclosing window uses at most four powers and the factor from the omitted exterior is inverse cubic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Filter MeasureTheory
open Network.Flow.Room (Enclosure octave_bounds)
open Network.Volume (Space)
open Acceleration.Start.Local (region region_measurable)
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Record
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {κ J : Type} [CommRing J] [Algebra ℝ J] {F G : Frame κ}
    {R X : Finset Site} {r c : ℝ} {m n : ℕ} {I : Flow.Family → Point 2 → J}
    {μ : Module.Dual ℝ J}

set_option maxHeartbeats 1100000

variable {η a : Wide}

theorem Decays.tail (h : Decays F G η c I μ) (hc : 1 ≤ c)
    (hf : 2 ≤ F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hr : 0 < r) (hu : r/2 ≤ 1)
    (ha : η.val ≤ a.val) :
    ∃ L B : ℝ, 0 < L ∧ 0 ≤ B ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → L*m ≤ (n:ℝ) →
      ∀ R ⊆ box m, η.val * gapCost G R.card ≤ 1 → ∀ X : Finset Site, box n ⊆ X → ∀ w : Fiber G (r/2) r R,
        ∀ f : Space → ℝ, (∀ y, ‖f y‖ ≤ ‖μ (I w.val (WithLp.ofLp y))‖) →
        Acceleration.Start.Transfer.amount c w.val * ‖∫ y in (region r X)ᶜ, f y‖ ≤
            B * ((m:ℝ)^4/(n:ℝ)^3) * Slot.price G a.val w.val := by
  obtain ⟨L,B,hL,hB,hI⟩ := h.window hf hp hl he hr hu ha
  have hm₀ := Far.mass_nonneg
  refine ⟨2*L/r,B * Far.mass * ((r/2)⁻¹)^3,by positivity,by positivity,
    fun m n hm hn hmn R hR hcard X hX w f hf₀ => ?_⟩
  let d := Acceleration.Start.Transfer.amount c w.val
  have hd : 0 < d := pow_pos (zero_lt_one.trans_le hc) _
  have hw := Slot.price_pos G a.val w.val
  let K := B*m^4 * Slot.price G a.val w.val
  have hK : 0 ≤ K := by unfold K; positivity
  have he₀ : ∀ᵐ y ∂volume.restrict (region r X)ᶜ, ‖d * f y‖ ≤ K * (‖y‖⁻¹)^6 := by
    filter_upwards [ae_restrict_mem (region_measurable r X).compl] with y hy
    rw [norm_mul,Real.norm_of_nonneg hd.le]
    refine (mul_le_mul_of_nonneg_left (hf₀ y) hd.le).trans
      (hI m hm R hR hcard w y (le_trans ?_ (Far.beyond hr hn hX hy)))
    rw [div_mul_eq_mul_div] at hmn
    linarith only [(div_le_iff₀ hr).mp hmn]
  have htail := Far.tail hr hn hX hK he₀
  rw [integral_const_mul,norm_mul,Real.norm_of_nonneg hd.le] at htail
  refine htail.trans_eq ?_
  unfold K
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
