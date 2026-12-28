module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Far

/-! An unused site represents the entrance while all lattice labels
on the observation panel stay unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark

open MeasureTheory NonGaussian Bridge Bridge.Arm Relative Relative.Weak
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} {P f : Site → I} {Z : Finset Site} {x y z w : Site}

theorem extend (P : Site → I) (Z : Finset Site) (a : I) :
    ∃ f : Site → I, ∃ w : Site, f w = a ∧ ∀ z ∈ Z, f z = P z := by
  classical
  obtain ⟨w, hw⟩ := Z.exists_notMem
  exact ⟨Function.update P w a, w, Function.update_self .., fun z hz =>
    Function.update_of_ne (show z ≠ w by rintro rfl; exact hw hz) ..⟩

variable [Fintype I] [Fintype E] (g : Bridge.Graph I E) {q : I → ℝ} {a b : I}

theorem pair_eq (q : I → ℝ) (hx : f x = P x) (hy : f y = P y) :
    (State.ofGraph g q f).pair x y = (State.ofGraph g q P).pair x y := by
  simp only [State.pair, State.ofGraph, map_div, relabel_evaluation, hx, hy]

theorem visit_eq (q : I → ℝ) (hx : f x = P x) (hy : f y = P y) (hz : f z = P z) :
    (State.ofGraph g q f).visit x y z = (State.ofGraph g q P).visit x y z := by
  simp only [State.visit, State.ofGraph, map_div, map_pow, map_mul, relabel_evaluation, hx, hy, hz]

theorem source_eq (q : I → ℝ) (he : ∀ z ∈ Z, f z = P z) {X Y : List Site}
    (h : ∀ z ∈ X++Y, z ∈ Z) (hx : x ∈ Z) (hy : y ∈ Z) :
    (State.ofGraph g q f).read (Weak.source X Y x y) =
      (State.ofGraph g q P).read (Weak.source X Y x y) := by
  have hX : X.map f = X.map P :=
    List.map_congr_left fun z hz => he _ (h z (List.mem_append_left _ hz))
  have hY : Y.map f = Y.map P :=
    List.map_congr_left fun z hz => he _ (h z (List.mem_append_right _ hz))
  simp only [State.ofGraph, Weak.source, map_div, map_pow, map_mul, relabel_evaluation,
    relabel_labels, hX, hY, he _ hx, he _ hy]

theorem interior {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (he : ∀ z ∈ Z, f z = P z) (h : Interior ν (State.ofGraph g q P) Z) :
    Interior ν (State.ofGraph g q f) Z := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy z hz => ?_, ?_⟩
  · rw [pair_eq g q (he x hx) (he y hy)]
    exact h.lower x hx y hy
  · rw [pair_eq g q (he x hx) (he y hy)]
    exact h.pair x hx y hy
  · rw [visit_eq g q (he x hx) (he y hy) (he z hz)]
    exact h.visit x hx y hy z hz
  intro X Y hs x hx y hy
  rw [source_eq g q he hs hx hy]
  exact h.source X Y hs x hx y hy

theorem pair_le (hu : q ≤ 1) (ha : f w = a) (hb : f y = b) (hx : q (f x) = 1) :
    pairResponse g q a b (f x) ≤ Real.sqrt (q a) * (State.ofGraph g q f).visit x w y := by
  simp only [State.ofGraph, State.visit, map_div, map_pow, map_mul, relabel_evaluation, ha, hb]
  rw [pairResponse_eq, hx, mul_one, ← XY.Current.fourier_inv, inv_div]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (hu b))) (fourier_nonneg _ (g.weaken_nonneg _) _)

variable [DecidableEq I]

theorem flow (hq : 0 ≤ q) (hu : q ≤ 1) (loc : I → Site) (P : Site → I) (A : Finset Site)
    (hr : ∀ z ∈ A, loc (P z) = z) (hs : ∀ z ∈ A, q (P z) = 1) (a : I) :
    ∃ f : Site → I, ∃ w : Site, f w = a ∧ (∀ z ∈ A, f z = P z) ∧
      Flow (clock f) (family g q a f) (State.ofGraph g q f) A w (Real.sqrt (q a)) := by
  obtain ⟨f, w, ha, he⟩ := extend P A a
  refine ⟨f, w, ha, he, Relative.flow g hq hu loc ?_ ha ?_⟩
  · exact fun z hz => (congrArg loc (he z hz)).trans (hr z hz)
  · exact fun z hz => (congrArg q (he z hz)).trans (hs z hz)

theorem mass_image (hq : 0 ≤ q) (a : I) (he : ∀ z ∈ Z, f z = P z)
    (hi : Set.InjOn P Z) :
    mass (family g q a f) Z = ∑ i ∈ Z.image P, response g q a i := by
  rw [mass, Finset.sum_image hi]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← he x hx]
  exact Marked.law_real g a (f x) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark
