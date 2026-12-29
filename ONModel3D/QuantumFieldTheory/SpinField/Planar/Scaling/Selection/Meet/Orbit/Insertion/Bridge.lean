module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge.Conditional

/-! Conditioning on the private readouts in the annulus preserves
the exponential mean-square estimate for a local hidden test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Separation (Outside history remote)
open MeasureTheory Filter NonGaussian Stress.Fixed
open Recovery Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Gap.Report (Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem extended_prediction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Measure (Site → H)} [IsProbabilityMeasure q] {r k m n j N : ℕ}
        {K : Site → Word H r → Law A} {B : ℝ} {f : Word H k → ℝ},
        k ≤ combine m r → m ≤ n → n ≤ j → j ≤ N → (m+16 ≤ n → Visits ν q id K n δ) →
        Test f B →
        let μ := pair K q
        let F := f ∘ word k Prod.fst
        (∫ e, |(μ[F | MeasurableSpace.comap (extended r n j N) inferInstance]) e -
            (μ[F | MeasurableSpace.comap (word n Prod.snd) inferInstance]) e|^2 ∂μ) ≤
          (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Separation.prediction hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A H _ _ _ _ _ _ _ _ q _ r k m n j N K B f hk hm hj hN hv hf
  let μ := pair K q
  let F : (Site → H) × (Site → A) → ℝ := f ∘ word k Prod.fst
  have hi : Integrable F μ := (hf.comp (word_measurable k measurable_fst)).integrable μ
  have he := same_mean K q hj hN hi (fun w => f (root hk (extract hm w))) (by
    intro p
    change f (word k Prod.fst p) = f (Separation.near hm (root hk) p)
    rw [Separation.near_root])
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h hk hm (hj.trans hN) hv hf)
  filter_upwards [he] with e he
  exact congrArg (fun z => |z - (μ[F | MeasurableSpace.comap
    (word n Prod.snd) inferInstance]) e|^2) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
