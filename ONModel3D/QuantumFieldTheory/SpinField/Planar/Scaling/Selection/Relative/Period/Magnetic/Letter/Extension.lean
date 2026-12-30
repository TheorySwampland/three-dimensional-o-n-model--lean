module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Letter.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Cost

/-! Obtain the analytic table of cylinder readings from magnetic
observations on stationary jets. The pattern weights are selected
after the visibility prices and the analytic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

open Speed.Depth.Chain.Scale.Nearby (TableSpace)
open Speed.Depth.Radial.Magnetic.Cost (choose depth)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Speed.Depth.Chain.Scale.Nearby

variable {ι α A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    [CompleteSpace G] (b : Basis ι ℝ E)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ι → MvPowerSeries ι ℝ} {p : Letter.Pattern A → MvPowerSeries ι ℝ}
    {O : Terminal.Observation ι α}
    {g : Letter.Pattern A → Network.Table.Map Ω → ℝ} {L : ℝ} {B : Letter.Pattern A → ℝ}

/-- No bound on the off-stationary coefficients of the letter law
is required. The bounds are imposed on the magnetic readings. -/
theorem letter_extension (U : Meet.Reading.Tests A X) (Λ : Meet.Reading.Exhaustion)
    (cost : ℕ → ℕ → ℝ) (hβ : 0 < β) (hb : β ≤ 1)
    (hP : AnalyticAt ℝ P (o β)) (hJ : P (o β) = J.toContinuousLinearMap)
    (hL : 0 ≤ L) (hB : ∀ t, 0 ≤ B t) (hg : ∀ t, Strip.Geometric (g t) (o β) L (B t))
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (ho : Selection.Scale.OneLoss O) (hO : Discrete F O)
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) (reading (rowValue R b β J P g)))
    (hp : ∀ t, Extension.Agrees (fun i => complexSeries ι (F i)) (reading (rowValue R b β J P g))
      (some t,[]) (complexSeries ι (p t))) :
    ∃ u : Letter.Pattern A → ℝ,
      (∀ t, 0 < u t) ∧ (∀ t, u t ≤ 1) ∧ (∀ t, u t * ‖U.word t.1 t.2‖ ≤ 1) ∧
      Tendsto (fun t => u t * ‖U.word t.1 t.2‖) cofinite (𝓝 0) ∧
      (∀ k, ∃ D ≥ (0:ℝ), ∀ t,
        u t * (∑ n ∈ Finset.range (depth Λ t), |cost k n| ^ k) ≤ D) ∧
      ∃ Y : (ι → ℝ) → TableSpace A, AnalyticAt ℝ Y 0 ∧
        ∀ t, complexSeries ι (MvPowerSeries.C (u t) * p t) - scalar (fun x => Y x t) ∈
          forceIdeal (fun i => complexSeries ι (F i)) := by
  obtain ⟨u,hu,hu',hw,ht,hs,hc'⟩ := choose U Λ cost B
  let y := rowValue R b β J P g
  have h := weighted_bound R b hβ hb hP hJ hL hB hg hu hs
  have H := reading_bound (y := fun t w => (u t:ℂ) * y t w) h
  have huT : Extension.Bounded (reading y) (fun t => (some t,[])) u := by
    intro v
    obtain ⟨D,hD,h'⟩ := H v
    refine ⟨D,hD,fun w t => ?_⟩
    have e := h' w t
    rw [Extension.move,reading_append,List.nil_append,Complex.ofReal_one,one_mul] at e
    rw [Extension.move,reading_append,List.nil_append]
    exact e
  exact ⟨u,hu,hu',hw,ht,hc',huT.emit hj hO hz hd ho.growth hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
