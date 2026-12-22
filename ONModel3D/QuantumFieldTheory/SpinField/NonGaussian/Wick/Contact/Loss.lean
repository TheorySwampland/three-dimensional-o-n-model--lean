module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The negative fourth cumulant is a symmetric multilinear form. If all
separated products gave zero, the entire value on one repeated window
would be bounded by the contribution of neighboring pairs of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

open Critical MeasureTheory

variable {μ : FieldLaw 2} {S : MomentFamily 2}

def pairMoment (μ : FieldLaw 2) (i : Fin 2) (f g : RealTest) : ℝ :=
  ∫ ω, ω (componentTest i f) * ω (componentTest i g) ∂μ.toMeasure

private theorem pair_comm (μ : FieldLaw 2) (i : Fin 2) (f g : RealTest) :
    pairMoment μ i f g = pairMoment μ i g f :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

def loss (μ : FieldLaw 2) (i : Fin 2) (a b c d : RealTest) : ℝ :=
  -fourthCumulant μ (EuclideanSpace.single i 1) ![a,b,c,d]

theorem loss_eq (μ : FieldLaw 2) (i : Fin 2) (a b c d : RealTest) :
    loss μ i a b c d =
      pairMoment μ i a b * pairMoment μ i c d +
      pairMoment μ i a c * pairMoment μ i b d +
      pairMoment μ i a d * pairMoment μ i b c -
      ∫ ω, ω (componentTest i a) * ω (componentTest i b) * ω (componentTest i c) *
        ω (componentTest i d) ∂μ.toMeasure := by
  simp only [loss, fourthCumulant, wickSum, neg_sub, Fin.prod_univ_four]
  rfl

private theorem loss_left (μ : FieldLaw 2) (i : Fin 2) (a b c d : RealTest) :
    loss μ i a b c d = loss μ i b a c d := by
  rw [loss_eq, loss_eq, pair_comm μ i b a]
  congr 1
  · ring
  · apply integral_congr_ae
    filter_upwards with ω
    ring

private theorem loss_middle (μ : FieldLaw 2) (i : Fin 2) (a b c d : RealTest) :
    loss μ i a b c d = loss μ i a c b d := by
  rw [loss_eq, loss_eq, pair_comm μ i c b]
  congr 1
  · ring
  · apply integral_congr_ae
    filter_upwards with ω
    ring

private theorem loss_right (μ : FieldLaw 2) (i : Fin 2) (a b c d : RealTest) :
    loss μ i a b c d = loss μ i a b d c := by
  rw [loss_eq, loss_eq, pair_comm μ i d c]
  congr 1
  · ring
  · apply integral_congr_ae
    filter_upwards with ω
    ring

private theorem loss_sum₁ (hm : RepresentsMoments μ S) (i : Fin 2)
    (s : Finset Site) (p : Site → RealTest) (b c d : RealTest) :
    loss μ i (∑ k ∈ s, p k) b c d = ∑ k ∈ s, loss μ i (p k) b c d := by
  obtain ⟨T, hT⟩ := exists_fourth_multilinear hm i
  have hu (a : RealTest) : Function.update ![0,b,c,d] 0 a = ![a,b,c,d] := by
    funext j
    fin_cases j <;> rfl
  have h := T.map_update_sum s 0 p ![0,b,c,d]
  simp_rw [hu, hT] at h
  simp only [loss, h, Finset.sum_neg_distrib]

private theorem loss_sum₂ (hm : RepresentsMoments μ S) (i : Fin 2)
    (s : Finset Site) (p : Site → RealTest) (a c d : RealTest) :
    loss μ i a (∑ k ∈ s, p k) c d = ∑ k ∈ s, loss μ i a (p k) c d := by
  rw [loss_left, loss_sum₁ hm]
  exact Finset.sum_congr rfl fun _ _ => loss_left ..

private theorem loss_sum₃ (hm : RepresentsMoments μ S) (i : Fin 2)
    (s : Finset Site) (p : Site → RealTest) (a b d : RealTest) :
    loss μ i a b (∑ k ∈ s, p k) d = ∑ k ∈ s, loss μ i a b (p k) d := by
  rw [loss_middle, loss_sum₂ hm]
  exact Finset.sum_congr rfl fun _ _ => loss_middle ..

private theorem loss_sum₄ (hm : RepresentsMoments μ S) (i : Fin 2)
    (s : Finset Site) (p : Site → RealTest) (a b c : RealTest) :
    loss μ i a b c (∑ k ∈ s, p k) = ∑ k ∈ s, loss μ i a b c (p k) := by
  rw [loss_right, loss_sum₃ hm]
  exact Finset.sum_congr rfl fun _ _ => loss_right ..

variable {f : RealTest} {r : ℝ}

theorem Window.cover (w : Window f r) (hm : RepresentsMoments μ S) (i : Fin 2)
    (hn : ∀ g, IsQuartet g → fourthCumulant μ (EuclideanSpace.single i 1) g ≤ 0)
    (hz : ∀ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) →
      Pairwise (fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) →
      fourthCumulant μ (EuclideanSpace.single i 1) g = 0) :
    -fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) ≤
      6 * ∑ k ∈ w.sites, loss μ i (w.cell k) (w.neighbors k) f f := by
  let R (a b : Site) := dist (w.center a) (w.center b) ≤ 2 * r
  let A (a b c d : Site) := loss μ i (w.cell a) (w.cell b) (w.cell c) (w.cell d)
  have hpos (a b c d) : 0 ≤ A a b c d := by
    apply neg_nonneg.mpr
    apply nonpos_of_nonneg hn
    intro j x
    fin_cases j
    · exact w.nonneg a x
    · exact w.nonneg b x
    · exact w.nonneg c x
    · exact w.nonneg d x
  have hzero (a b c d) (hab : ¬ R a b) (hac : ¬ R a c) (had : ¬ R a d)
      (hbc : ¬ R b c) (hbd : ¬ R b d) (hcd : ¬ R c d) : A a b c d = 0 := by
    have ab := w.disjoint hab
    have ac := w.disjoint hac
    have ad := w.disjoint had
    have bc := w.disjoint hbc
    have bd := w.disjoint hbd
    have cd := w.disjoint hcd
    unfold A loss
    apply neg_eq_zero.mpr
    apply hz
    · intro j
      fin_cases j
      · exact w.compact a
      · exact w.compact b
      · exact w.compact c
      · exact w.compact d
    · intro j k hjk
      fin_cases j <;> fin_cases k <;>
        first | exact (hjk rfl).elim | assumption | exact Disjoint.symm (by assumption)
  have h := cover_le w.sites R A hpos (fun _ _ _ _ => loss_left ..)
    (fun _ _ _ _ => loss_middle ..) (fun _ _ _ _ => loss_right ..) hzero
  unfold A at h
  simp_rw [← loss_sum₄ hm, ← loss_sum₃ hm, ← loss_sum₂ hm, ← loss_sum₁ hm, w.sum] at h
  have he : (fun _ : Fin 4 => f) = ![f,f,f,f] := by funext j; fin_cases j <;> rfl
  rw [he]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
end
