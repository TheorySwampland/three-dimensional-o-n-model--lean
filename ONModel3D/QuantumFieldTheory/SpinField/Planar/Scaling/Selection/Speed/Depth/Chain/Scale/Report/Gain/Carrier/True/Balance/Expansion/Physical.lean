module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Read
import Mathlib.Tactic.Positivity

/-! The actual finite posterior agrees with its expansion through
arbitrary order on a polynomial range of panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped le_combine)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Taylor (table)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Feedback (summed)
open Tier (Route)
open Real (log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def PosteriorExpansion (ν : ProbabilityMeasure Ω) (δ₀ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (ρ : Route A (Word A m)), ρ.kernel = Meet.Terminal.rule hc 0 →
    ∀ κ : ℝ, ∀ hκ : 0 < κ, ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
    ∃ I J L : ℕ, 1 ≤ I ∧ 1 ≤ J ∧ 1 ≤ L ∧
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∀ e > (0:ℝ), ∀ b > (0:ℝ), ∀ u a : ℕ,
    ∃ T > (0:ℝ), ∃ τ > (0:ℝ), ∃ η > (0:ℝ),
    ∀ (p q q' : Letters A) (f g H : ∀ i, Word A i → ℝ)
      (hl : Lower p κ) (hl' : Lower q κ), Homogeneous p → ∀ hh : Homogeneous q,
      Relative.Calibrated p I d D f → Relative.Calibrated q I d D g →
      ∀ {l : ℕ} (P : Sensor A 0 l) (O : Sensor A 0 (combine m l)) {δ : ℝ}, δ ≤ δ₀ →
      Reported ν q P κ δ → ∀ ho : Reported ν q' O κ δ,
      O = Tier.coarse (grouped P m) (Meet.Terminal.rule hc 0) →
      ∀ y > (0:ℝ), y ≤ η → distance (2*J) a p q ≤ y → Decays q (2*I) e y H →
      Couple.Shifts hh (2*I) b (y^(-(u:ℝ))) (summed q (Relative.variation p q f g)-summed q H) →
      ∀ N : ℕ, T*(1-log y) ≤ N → (N:ℝ) ≤ y^(-τ) →
      ∀ r : ℕ, L*r ≤ N → ∀ X : Word A N → ℝ, (∀ x, |X x| ≤ 1) →
      ReadsOn (fun i : ↥(box N) => i.val ∈ box r) X →
      Moment (table q' ho.entries_pos (box N)) k (y^((n:ℝ)/2))
        (Variation.predict (positive hl hκ) (box_subset (le_combine N m))
          (Meet.Terminal.support hc N) X -
          ∑ i ∈ range (n+1), posterior hc (positive hl' hκ) N i H X)

theorem physical_posterior {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), PosteriorExpansion ν δ₀ := by
  obtain ⟨δ₀,hδ₀,c,hc₀,C,hC,hdisp⟩ := display hν
  refine ⟨δ₀,hδ₀,?_⟩
  intro A _ _ _ _ m K hc ρ hr κ hκ n k hn hk
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨U,_,_,_,_,J,β,G,tr⟩ := tracked ρ
  let j := Fibre.order (t+1) k
  let B := Fibre.exponent (t+1)+26
  let I := (jetReserve B t+1)*j
  have hj : 2 ≤ j := by
    unfold j
    rw [fibre_order,pow_succ',mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hi : 1 ≤ I := by
    have hu := Nat.le_mul_of_pos_left j (Nat.succ_pos (jetReserve B t))
    exact le_trans (by omega) hu
  refine ⟨I,(t+2)*j,jetLength t,hi,(show 0 < (t+2)*j from Nat.mul_pos (by omega) (by omega)),jetLength_pos t,?_⟩
  intro d hd D _ e he b hb u a
  obtain ⟨R,hR⟩ := jetRadius_exists B t j I k u hd he hb hc₀
  obtain ⟨T,hT,τ,hτ,η,hη,hu⟩ := hR.setup le_rfl hj le_rfl hd he hb hc₀ D C κ m a
  refine ⟨T,hT,τ,hτ,η,hη,?_⟩
  intro p q q' f g H hl hl' hhp hh hf hg l P O δ hδ hP ho hO y hy₀ hy hdis hH hZ N hN hN' r hlen X hx hX
  obtain ⟨Q,hQ⟩ := hu y hy₀ hy N hN hN'
  have hread : Reads (Tier.duo (grouped P m) J) O (β ∘ Prod.snd) := by
    rw [hO,← hr]
    exact reads_last tr.channel _
  have h₀ := hdisp hP ho J β hh hδ hread
  have hr₀ : r ≤ N/jetLength t := (Nat.le_div_iff_mul_le (jetLength_pos t)).mpr
    (by rwa [Nat.mul_comm])
  exact hQ.read hκ he hb hc₀ hC.le hk le_rfl hl hl' hhp hh hdis hf hg hH hZ tr hr h₀ X hx
    (fun x y hxy => hX x y fun i hi => hxy i (box_subset hr₀ hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
