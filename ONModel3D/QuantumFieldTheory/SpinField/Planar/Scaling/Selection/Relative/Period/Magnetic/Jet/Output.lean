module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Network

/-! Pass from the magnetic entries to the two inputs of the analytic
extension. Unused rows stay zero. Only undifferentiated readings
have to agree with the prescribed stationary series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open MvPowerSeries Measured Direction
open UniqueCFT.Rigidity.Arc (QuotientRing complexSeries)

section

variable {ι X Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {d : Direction ι X} {g : Λ → X → ℝ} {y : Λ → List ι → ℂ}
    (q : ∀ M, Evaluation d F M hz) {p : Λ → MvPowerSeries ι ℝ}

theorem readings (hg : ∀ t, AnalyticAt ℝ (g t) (d.point 0))
    (hy : ∀ t w, y t w = Complex.ofReal (d.read 0 (g t) w))
    (hp : ∀ M t, (q M).value 0 (g t) = Separated.project F M (QuotientRing.read F M (p t))) :
    Linear.JetReading (fun i => complexSeries ι (F i)) (reading y) ∧
    ∀ t, Extension.Agrees (fun i => complexSeries ι (F i)) (reading y)
      (some t,[]) (complexSeries ι (p t)) := by
  let V (M) (z : Option Λ × List ι) :=
    z.1.elim (0 : Separated.Quotient F M) (fun t => (q M).follow 0 (g t) z.2)
  have ht : Tracks F (reading y) V := by
    apply tracks_of_euler hz
    · rintro M ⟨_|t,w⟩
      · exact (congrArg Complex.ofReal (map_zero _)).trans Complex.ofReal_zero
      exact (congrArg Complex.ofReal ((q M).constant (hg t) w)).trans (hy t w).symm
    rintro M n hn ψ ⟨_|t,w⟩
    · simp only [V,reading,Option.elim_none,map_zero,zero_mul,Finset.sum_const_zero]
      exact map_zero (Scalar.E n)
    exact (q M).euler_word (hg t) w hn ψ
  exact ⟨ht.jets,fun t => ht.agrees fun M => hp M t⟩

end

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] [CompleteSpace G] (b : Basis ι ℝ E)
    {F : ι → MvPowerSeries ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    (hβ : 0 < β) (hb : β ≤ 1) (hP : AnalyticAt ℝ P (o β))
    (hJ : P (o β) = J.toContinuousLinearMap)
    (q : ∀ M, Evaluation (insertion R b hβ hb hP hJ) F M hz)
    {p : Λ → MvPowerSeries ι ℝ}

omit [DecidableEq ι] in
theorem row_readings {g : Λ → Network.Table.Map Ω → ℝ} (hg : ∀ t, AnalyticAt ℝ (g t) (o β))
    (hp : ∀ M t, (q M).value 0 (g t) = Separated.project F M (QuotientRing.read F M (p t))) :
    Linear.JetReading (fun i => complexSeries ι (F i)) (reading (rowValue R b β J P g)) ∧
    ∀ t, Extension.Agrees (fun i => complexSeries ι (F i)) (reading (rowValue R b β J P g))
      (some t,[]) (complexSeries ι (p t)) :=
  readings q (by rw [insertion_zero]; exact hg)
    (fun t => read_row R b hβ hb hP hJ (g := g) (t := t) (hg t)) hp

omit [DecidableEq ι] in
theorem entry_readings [MeasurableSpace Λ] {g : Network.Table.Map Ω → Network.Table.Map Λ}
    (hg : AnalyticAt ℝ g (o β))
    (hp : ∀ M t, (q M).value 0 (fun x => g x t) =
      Separated.project F M (QuotientRing.read F M (p t))) :
    Linear.JetReading (fun i => complexSeries ι (F i)) (reading (entry R b β J P g)) ∧
    ∀ t, Extension.Agrees (fun i => complexSeries ι (F i)) (reading (entry R b β J P g))
      (some t,[]) (complexSeries ι (p t)) :=
  row_readings R b hβ hb hP hJ q (g := fun t x => g x t)
    (fun t => ((Network.Table.eval t).analyticAt _).comp hg) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
