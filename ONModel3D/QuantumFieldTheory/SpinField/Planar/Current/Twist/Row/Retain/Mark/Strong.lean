module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior

/-! Strong local readings are needed only on the observation panel.
They are preserved by any further decrease of the graph radii.
A lower bound on ordinary pairs is imposed only on the clean tile. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark

open MeasureTheory NonGaussian Bridge Bridge.Arm Relative Relative.Weak
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E]

structure Strong (ν : ProbabilityMeasure (SpinConfiguration 2)) (g : Bridge.Graph I E)
    (q : I → ℝ) (P : Site → I) (A : Finset Site) : Prop where
  pair : ∀ x ∈ A, ∀ y ∈ A, (State.ofGraph g q P).pair x y ≤ twoPoint ν (x-y)
  visit : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    (State.ofGraph g q P).visit x u v ≤ fourPoint ν x x u v
  source : ∀ X Y, (∀ z ∈ X++Y, z ∈ A) → ∀ u ∈ A, ∀ v ∈ A,
    (State.ofGraph g q P).read (Weak.source X Y u v) ≤ Dipole.corr ν (Weak.source X Y u v)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {g : Bridge.Graph I E}
  {P : Site → I} {A Z : Finset Site} {q r : I → ℝ}

theorem Strong.restrict (h : Strong ν g q P Z) (hz : A ⊆ Z) : Strong ν g q P A :=
  ⟨fun x hx y hy => h.pair x (hz hx) y (hz hy),
    fun x hx u hu v hv => h.visit x (hz hx) u (hz hu) v (hz hv),
    fun X Y hs u hu v hv => h.source X Y (fun z hz' => hz (hs z hz')) u (hz hu) v (hz hv)⟩

theorem reading_mono (g : Bridge.Graph I E) (hr : r ≤ q) (P : Site → I)
    (p : XY.Charge Site) :
    (State.ofGraph g r P).read p ≤ (State.ofGraph g q P).read p := by
  simp only [State.ofGraph, XY.fourier_eq]
  exact comparison _ (g.weaken_nonneg r) (g.weaken_mono hr) _ _ _

theorem Strong.weaken (h : Strong ν g q P A) (hr : r ≤ q) : Strong ν g r P A :=
  ⟨fun x hx y hy => (reading_mono g hr P _).trans (h.pair x hx y hy),
    fun x hx u hu v hv => (reading_mono g hr P _).trans (h.visit x hx u hu v hv),
    fun X Y hs u hu v hv => (reading_mono g hr P _).trans (h.source X Y hs u hu v hv)⟩

theorem Strong.interior (h : Strong ν g q P A) (hc : ∀ x ∈ A, q (P x) = 1)
    (hl : ∀ x ∈ A, ∀ y ∈ A, twoPoint ν (x-y)/2 ≤ response g q (P x) (P y)) :
    Interior ν (State.ofGraph g q P) A := by
  refine ⟨?_, h.pair, h.visit, h.source⟩
  intro x hx y hy
  have hxy := hl x hx y hy
  rw [response, hc x hx, hc y hy, Real.sqrt_one, one_mul, one_mul] at hxy
  simpa only [State.pair, State.ofGraph, map_div, relabel_evaluation] using hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark
