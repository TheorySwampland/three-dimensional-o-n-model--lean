module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Wick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late

/-! The inputs of the combination in terms of the statements of the other modules:
the interval bound and the monotonicity from summable/triangle.md, the contact from
summable/contact.md, and the defect of a halving from summable/loss.md, whose
infrared hypotheses are the outputs of `Frame`. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ e : ℕ → ℝ}

theorem interval_of_cost (h : BoundaryState β ν) (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hp : Ratio.Positive i j ν) (hc : Ratio.IsCost i j ν μ e) (ht : Ratio.Transfer i j ν e)
    (hs : Ratio.Single i j ν μ) (hh : Ratio.Hilbert i j ν) : Interval i j ν := by
  obtain ⟨C, hC, hb⟩ := Ratio.interval_defect h hN hij hp hc ht hs hh 2
  exact ⟨μ, fun l => (hc.error l).trans (hc.left l), hc.summable, C, hC,
    .of_forall fun a p b hpa hab => hb p a b hpa hab⟩

theorem late_of_steady (h : BoundaryState β ν) (hij : i ≠ j) (hp : Ratio.Positive i j ν)
    (hc : Ratio.IsCost i j ν μ e) (ht : Ratio.Transfer i j ν e) (hs : Ratio.Smooth i j ν)
    (hw : Ratio.Narrow i j ν) (hu : Ratio.Steady i j ν) : Late i j ν :=
  fun _ hε => Ratio.late_le h hij hp hc ht hs hw hu hε

theorem touch_of_split (h : BoundaryState β ν) (hN : 3 ≤ N.val) (hij : i ≠ j)
    (hs : Contact.Split N) (hp : Contact.Spectral N) : Touch i j ν := by
  obtain ⟨k, hk⟩ : ∃ k : Fin N, k ∉ ({i, j} : Finset (Fin N)) := by
    by_contra! hn
    have h₁ := Finset.card_le_card fun k (_ : k ∈ Finset.univ) => hn k
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    have h₂ := h₁.trans (Finset.card_insert_le i {j})
    rw [Finset.card_singleton] at h₂
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  intro M c hc
  obtain ⟨K, hK, hb⟩ := Contact.contact_of hs hp h hij (Ne.symm hk.1) (Ne.symm hk.2) M hc
  exact ⟨K, hK, fun R hR => hb R (one_le_two.trans hR)⟩

/-- The three infrared hypotheses of summable/loss.md (3) hold under quadratic growth. -/
theorem drop_of_arrival (h : BoundaryState β ν) (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hp : Ratio.Positive i j ν) (hq : Quadratic ν) (hd : Ratio.Far.Arrival i j ν) :
    Ratio.Drop i j ν :=
  Ratio.Far.drop h hij hp (Frame.amplitude hN h hij hq) (Frame.newtonian hN h hij hq)
    (Frame.wick hN h hij hq) hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
