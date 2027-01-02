module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Ratio

/-! Multiply the finitely many unit ratios into the actual measured dual entry. This includes the empty template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open UniqueCFT.Rigidity.Arc (Jet)
open Acceleration.Start.Realization.Response (Matches)
open Selection.Letter.Period.Magnetic.Print (Character)
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {a b : Jet ℂ n} {χ : ℝ → Jet ℂ n} {x d s : ℝ}

theorem read_multiplier (h : Character χ) (hd : 0 < d) (hs : 0 < s)
    (hf : Matches f a) (hg : Matches g (χ s * χ s)) (ha : χ d ^ 2 * a = χ x * χ s) :
    Matches (fun t => f t / g t) (multiplier χ d x s) :=
  quotient_product hf hg ((h.unit hs).mul (h.unit hs)) (ratio_pair h hs hd ha)

theorem product {ι : Type} [Fintype ι] {r : ι → ℝ → ℝ} {c : ι → Jet ℂ n}
    (h : ∀ i, Matches (r i) (c i)) (hg : Matches g b) :
    Matches (fun t => (∏ i, r i t) * g t) ((∏ i, c i) * b) := by
  suffices ∀ S : Finset ι, Matches (fun t => (∏ i ∈ S, r i t) * g t)
      ((∏ i ∈ S, c i) * b) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,one_mul] using hg
  | @insert i S hi ih =>
    simpa only [Finset.prod_insert hi,mul_assoc] using (h i).mul ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
