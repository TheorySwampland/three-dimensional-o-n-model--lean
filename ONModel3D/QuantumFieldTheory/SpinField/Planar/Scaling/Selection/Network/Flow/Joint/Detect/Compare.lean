module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Table

/-! An implication between coefficient kernels of two formal charts
passes to the projected kernels of a common analytic response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Module
open UniqueCFT.Rigidity.Arc (complexSeries QuotientRing)
open Letter.Period

variable {Ω Λ G E ι : Type} [Fintype ι]

def Covers (X : Ω → MvPowerSeries ι ℝ) (Y : Λ → MvPowerSeries ι ℝ) : Prop :=
  ∀ x : ι → ℂ,
    (∀ j, PowerSeries.coeff 1 (Branch.line x (complexSeries ι (Y j))) = 0) →
    ∀ i, PowerSeries.coeff 1 (Branch.line x (complexSeries ι (X i))) = 0

variable [MeasurableSpace Ω] [MeasurableSpace Λ] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω ⊕ Λ → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Table.Map (Ω ⊕ Λ)} {ρ K β : ℝ} [CompleteSpace G]
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Table.Map (Ω ⊕ Λ) → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    (b : Basis ι ℝ E) (hβ : 0 < β) (hb : β ≤ 1) (hp : AnalyticAt ℝ P (o β))
    (hj : P (o β) = J.toContinuousLinearMap)
    {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0}
    (q : ∀ M, Letter.Period.Magnetic.Direction.Evaluation (Letter.Period.Magnetic.insertion R b hβ hb hp hj) F M hz)
    {X : Ω → MvPowerSeries ι ℝ} {Y : Λ → MvPowerSeries ι ℝ}

theorem compare (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (h : Covers X Y)
    (hL : ∀ M t, (q M).value 0 (fun x => x t) =
      Separated.project F M (QuotientRing.read F M (Sum.elim X Y t))) (g : G)
    (hr : right (R.map (β/2) β (o (β/2)) g) = 0) :
    left (R.map (β/2) β (o (β/2)) g) = 0 := by
  have ht := fun i => tangent R b hβ hb hp hj q hd hL i g
  have hs := h (fun i => (b.repr (J g) i : ℂ))
  apply Table.ext
  intro i
  rw [left_apply]
  apply Complex.ofReal_injective
  rw [← ht (.inl i)]
  change _ = ((0:ℝ) : ℂ)
  rw [Complex.ofReal_zero]
  refine hs (fun j => ?_) i
  have hj := ht (.inr j)
  rw [← right_apply,hr] at hj
  exact hj.trans Complex.ofReal_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
end
