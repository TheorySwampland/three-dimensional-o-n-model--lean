module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Context
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the two real comparison constants before setting the degree, the accuracy, the volume multiplier or the positions. Keep the sensor tolerance selected in the physical experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j d t k i n₀ : ℕ} {p : Site}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {P : Sensor A 0 L}
    {Q : Model (↥(domain m j) → A)} {r η M D E B W : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Reference.Expansion ℕ A X}

theorem small {C j : ℕ} (hC : 1 ≤ C) {H : ℝ} (hj : H ≤ j) :
    exp (-(((C*j:ℕ):ℝ)^2)) ≤ exp (-H*j) := by
  rw [neg_mul,exp_le_exp,neg_le_neg_iff,sq]
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_mul_of_pos_left j hC)
  exact (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)).trans
    (mul_le_mul hh hh (Nat.cast_nonneg _) (Nat.cast_nonneg _))

set_option maxHeartbeats 1800000 in
theorem available (hν : IsFreeBoundaryState betaChi ν)
    (hp : Production l T K U) (hc : Meet.Mixing.Interior K) :
    ∃ M ≥ (1:ℝ), ∃ D > (0:ℝ), ∃ n₀ ≥ 1, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ C ≥ 1,
      ∀ k : ℕ, ∀ α > (0:ℝ), ∀ H : ℝ, ∀ᶠ a in late l T,
      ∀ hb : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ {L : ℕ} (P : Sensor A 0 L), Repeated L P.read →
      let Q := table hb (domain m (C*a.2)) x
      Measured P ν Q → Relay.Restore.Passive hc P (C*a.2) (TreeJet.Transfer.ring hν).choose →
      Context ν hc P Q N n₀ k (Arm.test α k a.2) (exp (-H*a.2)) M D := by
  obtain ⟨M,hM⟩ := make_forward hν
  obtain ⟨D,hD,n₁,h₁⟩ := uniform hν
  obtain ⟨N₀,n₂,hN₀,h₂⟩ := Relay.Epoch.Fixed.resolution hν
  let n₀ := max 1 (max n₁ n₂)
  refine ⟨M,hM.1,D,hD,n₀,le_max_left ..,N₀,hN₀,?_⟩
  intro N hN C hC k α hα H
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (h₂ N hN)
  have ht := Domain.transferable hp hC (TreeJet.Layout.budget m N) k hα
    (by norm_num : (0:ℝ) < 1/2) le_rfl H
  filter_upwards [ht,late_high.eventually_ge_atTop j₀,
    late_high.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop H)]
    with a ha hj hh hb x hx L P hr Q hq hs
  have h : Relay.Relative.Resolution ν (C*a.2) N n₂ (TreeJet.Transfer.ring hν).choose :=
    hj₀ _ (hj.trans (Nat.le_mul_of_pos_left a.2 hC))
  refine ⟨hν,hr,hq,hs,?_,ha hb x hx _,small hC hh,(exp_pos _).le,hM,hD.le,le_max_left ..,
    fun n hn => h₁ n ((le_max_of_le_right (le_max_left ..)).trans hn)⟩
  intro A' _ _ _ _ m' L' K' hi P' Q' hR hm hS d n p u hd hn I _ V hv
  exact h hi P' Q' hR hm hS u hd ((le_max_of_le_right (le_max_right ..)).trans hn) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
