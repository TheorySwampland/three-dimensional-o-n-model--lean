module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Contract

/-! The sum over independent marks is the contracted pair of Appell tables times one
corrected overlap per coarse label, deficit-mirror.md, L2–L3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R K f n : ℕ} {p : ℤ} {b : ℝ}

theorem product_layer (V : Fin n → Finset Site) (w : Fin n → ℕ) (E : Fin n → Site → Site → ℝ)
    (a : ℤ → ℝ) (σ : SpinConfiguration N) :
    ∏ l, layer i j ν R K p (V l) (w l) (E l) a σ =
      ∑ z ∈ Fintype.piFinset (fun l => coarseSet K (V l)), ∏ l,
        (E l (z l).1 (z l).2.1 * a (z l).2.2) *
          doublet i j ν R p (w l) (z l).1 (z l).2.1 (z l).2.2 σ := by
  rw [← prod_univ_sum (fun l => coarseSet K (V l)) (fun l (z : Mark) =>
    (E l z.1 z.2.1 * a z.2.2) * doublet i j ν R p (w l) z.1 z.2.1 z.2.2 σ)]
  refine prod_congr rfl fun l _ => ?_
  rw [sum_coarse]
  simp only [layer, mul_sum, mul_assoc]

/-- The fine part before the contraction. -/
def paired (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (S : Fin f → Finset Site) (o : Fin f → Site) (d : Fin f → ℕ)
    (H : Fin f → Site → Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ y ∈ Fintype.piFinset S, rows o d H (fun x => appellAt i j ν R x σ) y *
    rows o d H (fun x => appellAt i j ν R x (flip p σ)) y

theorem observable_split (hr : IsReflectionPositiveState ν.toMeasure)
    (x y : Fin f → Site) (w : Fin n → ℕ) (z : Fin n → Mark) (σ : SpinConfiguration N) :
    observable i j ν R (place p w (Sum.elim (fun l => (x l,y l,0)) z)) σ =
      appellAt i j ν R x σ * appellAt i j ν R y (flip p σ) *
        ∏ l, doublet i j ν R p (w l) (z l).1 (z l).2.1 (z l).2.2 σ := by
  rw [← appell_reflect hr]
  rfl

/-- Fix the depth of each coarse label. Contracting the row slots first gives the same
sum as independently choosing positions at all labels. -/
theorem experiment_eq (hr : IsReflectionPositiveState ν.toMeasure)
    {S : Fin f → Finset Site} {o : Fin f → Site} {d : Fin f → ℕ}
    {H : Fin f → Site → Site → ℝ} (h : ∀ l, Local (o l) (d l) b (H l))
    (hs : ∀ l, ∀ x ∈ S l, cell (o l) (d l) x ⊆ S l)
    (V : Fin n → Finset Site) (w : Fin n → ℕ) (E : Fin n → Site → Site → ℝ)
    (a : ℤ → ℝ) (σ : SpinConfiguration N) :
    experiment i j ν R p w (choices K S V)
      (weight (fun l => rowGram (o l) (d l) (H l)) E a) σ =
      paired i j ν R p S o d H σ * ∏ l, layer i j ν R K p (V l) (w l) (E l) a σ := by
  rw [experiment, choices, sum_tag, sum_fine, paired, rows_contract h hs, product_layer, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [observable_split hr, Fintype.prod_sum_type, prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
