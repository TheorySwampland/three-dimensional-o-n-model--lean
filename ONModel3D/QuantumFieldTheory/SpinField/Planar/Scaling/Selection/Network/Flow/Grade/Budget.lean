module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Reading

/-! An arbitrary graph estimate with an exponent strictly larger than twenty gives a lifted analytic response around the original reference table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound diagram)
open Diagram (Graph)

variable {κ : Type} [Fintype κ] {F : Frame κ} {a Δ A B C : ℝ} {K : Kernel 2}
    {k : Kit κ} {m : ℕ}

def Budget (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (A B C : ℝ) (m : ℕ) : Prop :=
  ∀ ω : Graph A B, |diagram K Δ k B ω.2.val| ≤ C^Diagram.endpoints ω.1 *
    (B⁻¹)^(m * Diagram.marks ω.1)

theorem Budget.base (hw : Budget K Δ k A B C m) (hc : 0 < C) (hb : 1 < B) (hm : 20 ≤ m) :
    Diagram.Weight.Bound C (fun ω : Graph A B => diagram K Δ k B ω.2.val) := by
  intro ω
  exact (hw ω).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_pos.mpr (one_pos.trans hb)).le (inv_le_one_of_one_le₀ hb.le)
      (Nat.mul_le_mul_right _ hm)) (pow_pos hc _).le)

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (pay)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] {N : Tuning κ}
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r : ℕ} {V : Family → ℝ}

theorem Budget.reading (hw : Budget K Δ k F.protect F.ratio.val F.cost m)
    (h : Sound K Δ k F.protect F.ratio.val) (hf : Fit F) (hm : 20 ≤ m)
    (ha : 1 ≤ a) (hs : a * (F.ratio.val⁻¹)^m ≤ markPrice F.ratio.val)
    (s : F.Solvable ι N r (baseline F.period h F.cost_pos (hw.base F.cost_pos (Gain.large F) hm)) V) :
    ∃ t : Gain F (baseline F.period h F.cost_pos (hw.base F.cost_pos (Gain.large F) hm)),
      t.a = a ∧ Nonempty (t.Reading s.response) := by
  obtain ⟨t,ht⟩ := initial (F := F) h ha (pay h F.cost_pos (zero_lt_one.trans_le ha) hs hw)
    (hw.base F.cost_pos (Gain.large F) hm)
  exact ⟨t,ht,t.reading s hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
