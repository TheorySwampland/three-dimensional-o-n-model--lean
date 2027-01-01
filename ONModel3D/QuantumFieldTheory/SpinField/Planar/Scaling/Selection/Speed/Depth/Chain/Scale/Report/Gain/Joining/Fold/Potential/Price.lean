module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction

/-! Normalize the background and direction together to obtain the multilinear bound at arbitrary amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Form Pair extract update)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Meet.Reading (positive Hilbert)
open Meet.Green (discount discount_pos)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean_decays)
open Actual.Update.Ring (input)

variable {ν : ProbabilityMeasure Ω} {η δ : ℝ}

theorem priced (h : Screen ν η) (m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {s : ℕ} {v : Input A s} {D : ℝ}, Step ν hc q z η → 0 < D →
        Decays q (input d k) δ D v.1.1 → Decays q (input d k) δ D v.2.1 →
        Decays z k c (C*D^(d+1)) (forward hc hq z d v.1.1 v.2.1) := by
  obtain ⟨c,hc',B,hB,hb⟩ := tail h m d k hk hδ zero_lt_one
  refine ⟨c,hc',B+B,by positivity,?_⟩
  intro A _ _ _ _ q z K hc hq hz s v D hs hD h₁ h₂
  let u := D⁻¹ • v
  have ht₁ : Decays q (input d k) δ 1 u.1.1 := by
    simpa only [u,Prod.smul_fst,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using h₁.scale D⁻¹
  have ht₂ : Decays q (input d k) δ 1 u.2.1 := by
    simpa only [u,Prod.smul_fst,Prod.smul_snd,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using h₂.scale D⁻¹
  have ht := zeroMean_decays hk (hb hc hq hz hs ht₁ ht₂)
  have he := (forward_form hc hq z s d).scale D u
  rw [show D • u = v from smul_inv_smul₀ hD.ne' v] at he
  rw [he]
  simpa only [forward,abs_of_pos (pow_pos hD (d+1)),mul_comm (D^(d+1))] using ht.scale (D^(d+1))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
