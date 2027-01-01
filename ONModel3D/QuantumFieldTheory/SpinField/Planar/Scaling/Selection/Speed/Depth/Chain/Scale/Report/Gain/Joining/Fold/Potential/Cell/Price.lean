module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tame

/-! Uniform bounds for the uncentered increments, including the posterior at order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Cell

open Actual.Update.Power (Pair extract center)
open Actual.Jet (Panel curve point discount_power)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open Actual.Update.Field (increment_sum)
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ : ℝ}

set_option maxHeartbeats 850000


theorem increment_form (s d : ℕ) :
    Update.Power.Form (d+1) (fun v : Input A s => increment hc hq d v.1.1 v.2.1) := by
  have h : Update.Power.Form (d+1) (fun v : Input A s => diagonal hc hq d v.1.1 v.2.1) := by
    intro I _ v
    choose L hL using fun N => mixed_form hc hq s N d v
    refine ⟨fun w N => L N w,fun a => ?_⟩
    funext N
    refine (hL N a).trans ?_
    rw [Finset.sum_apply]
    rfl
  exact h.map Update.Field.increment

theorem priced (h : Screen ν η) (m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {s : ℕ} {v : Input A s} {D : ℝ}, Step ν hc q z η → 0 < D →
        Decays q (Update.Ring.input d k) δ D v.1.1 → Decays q (Update.Ring.input d k) δ D v.2.1 →
        Decays z k c (C*D^(d+1)) (increment hc hq d v.1.1 v.2.1) := by
  obtain ⟨c,hc',B,hB,hb⟩ := tail h m d k hk hδ zero_lt_one
  refine ⟨c,hc',B,hB,?_⟩
  intro A _ _ _ _ q z K hc hq hz s v D hs hD h₁ h₂
  let u := D⁻¹ • v
  have ht₁ : Decays q (Update.Ring.input d k) δ 1 u.1.1 := by
    simpa only [u,Prod.smul_fst,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using h₁.scale D⁻¹
  have ht₂ : Decays q (Update.Ring.input d k) δ 1 u.2.1 := by
    simpa only [u,Prod.smul_fst,Prod.smul_snd,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using h₂.scale D⁻¹
  have ht := hb hc hq hz hs ht₁ ht₂
  have he := (increment_form hc hq s d).scale D u
  rw [show D • u = v from smul_inv_smul₀ hD.ne' v] at he
  rw [he]
  simpa only [abs_of_pos (pow_pos hD (d+1)),mul_comm (D^(d+1))] using ht.scale (D^(d+1))

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
