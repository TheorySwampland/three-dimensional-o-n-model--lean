module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Cell

/-! Integrals of the three envelopes used in the shell argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Insertion.Small Wick Metric Finset

variable {n : ℕ} {i j : Fin n} {L : Fin n → Set (Point 2)} {u v : ℝ}

def cellCost (Δ : ℝ) (L : Fin n → Set (Point 2)) (i j : Fin n) : ℝ :=
  (n:ℝ) * max 1 (∏ b, regionCost Δ L i j b)

theorem cellCost_nonneg (Δ : ℝ) (L : Fin n → Set (Point 2)) (i j : Fin n) :
    0 ≤ cellCost Δ L i j := by unfold cellCost; positivity

def pairMajorant (Δ : ℝ) (L : Fin n → Set (Point 2)) (i j : Fin n)
    (x : Point 2) (u v : ℝ) : Config 2 n → ℝ :=
  (cell L i j x u v).indicator (envelope Δ i)

theorem pairMajorant_nonneg (Δ : ℝ) (L : Fin n → Set (Point 2)) (i j : Fin n)
    (x : Point 2) (u v : ℝ) (y : Config 2 n) : 0 ≤ pairMajorant Δ L i j x u v y :=
  Set.indicator_nonneg (fun y _ => envelope_nonneg Δ i y) _

theorem pairMajorant_integral (hΔ : 0 < Δ) (hΔ' : Δ < 3/2)
    (hL : ∀ b, volume (L b) ≠ ⊤) (hL' : ∀ b, MeasurableSet (L b))
    (hu : 0 < u) (hv : 0 < v) (hv' : v ≤ 1)
    (hij : i = j → v = 1) (x : Point 2) :
    Integrable (pairMajorant Δ L i j x u v) ∧
      (∫ y, pairMajorant Δ L i j x u v y) ≤ cellCost Δ L i j * u^3 * v^(3-2*Δ) := by
  have hr := region_finite hL i j x u v
  have hd (b) : 0 < sizeScale j v b := by unfold sizeScale; split <;> positivity
  have hm := cell_measurable hL' i j x u v
  have hi (a : Fin n) (_ha : a ∈ univ) :
      IntegrableOn (magneticWeight Δ (order i a)) (cell L i j x u v) :=
    (magneticWeight_box hΔ hΔ' hr hd _).1
  unfold pairMajorant
  refine ⟨(integrable_indicator_iff hm).mpr (integrable_finsetSum _ hi), ?_⟩
  rw [integral_indicator hm]
  unfold envelope
  rw [integral_finsetSum _ hi]
  have he (a : Fin n) (_ha : a ∈ univ) :
      (∫ y in cell L i j x u v, magneticWeight Δ (order i a) y) ≤
        max 1 (∏ b, regionCost Δ L i j b) * u^3 * v^(3-2*Δ) := by
    refine (expense_product hΔ hΔ' hr hd (order_last i a)).trans ?_
    refine (prod_le_prod₀ (fun b _ => expense_nonneg hΔ hΔ' hr hd b)
      (fun b _ => region_bound hΔ hu hv hv' hij x b)).trans ?_
    simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cellCost]
  ring

def orbitCost (Δ : ℝ) (L : Fin (n+1) → Set (Point 2)) (i : Fin (n+1)) : ℝ :=
  (2:ℝ)^3 * volume.real (closedBall (0 : Point 2) 1) *
    ∏ b : Fin n, (((n:ℝ)+2) * rowCost Δ 1 (L (i.succAbove b)))

def orbitMajorant (Δ : ℝ) (L : Fin (n+1) → Set (Point 2)) (i : Fin (n+1))
    (x : Point 2) (u : ℝ) (y : Config 2 (n+1)) : ℝ :=
  (closedBall x (2*u)).indicator (fun _ => (1:ℝ)) (y i) *
    (Set.univ.pi (L ∘ i.succAbove)).indicator (orderedWeight Δ x) (y ∘ i.succAbove)

theorem orbitMajorant_nonneg (Δ : ℝ) (L : Fin (n+1) → Set (Point 2)) (i : Fin (n+1))
    (x : Point 2) (u : ℝ) (y : Config 2 (n+1)) : 0 ≤ orbitMajorant Δ L i x u y :=
  mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_nonneg (fun z _ => orderedWeight_nonneg Δ x z) _)

theorem orbitMajorant_integral {L : Fin (n+1) → Set (Point 2)} (i : Fin (n+1))
    (hΔ : 0 < Δ) (hΔ' : Δ < 3/2)
    (hL : ∀ b, volume (L b) ≠ ⊤) (hL' : ∀ b, MeasurableSet (L b))
    (hu : 0 < u) (x : Point 2) :
    Integrable (orbitMajorant Δ L i x u) ∧
      (∫ y, orbitMajorant Δ L i x u y) ≤ orbitCost Δ L i * u^3 := by
  let A := closedBall x (2*u)
  let T := Set.univ.pi (L ∘ i.succAbove)
  let f := A.indicator (fun _ => (1:ℝ))
  let g := T.indicator (orderedWeight Δ x)
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => hL' _
  have hf : Integrable f := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const ((isCompact_closedBall _ _).measure_lt_top.ne))
  obtain ⟨hi,he⟩ := orderedWeight_box (L := L ∘ i.succAbove) hΔ hΔ'
    (fun _ => hL _) (d := fun _ => 1) (fun _ => one_pos) x
  have hg : Integrable g := (integrable_indicator_iff hT).mpr hi
  have hfg := hf.mul_prod hg
  have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) i
  refine ⟨(hm.integrable_comp hfg.aestronglyMeasurable).mpr hfg, ?_⟩
  have hp := hm.integral_comp' (fun p => f p.1 * g p.2)
  change (∫ y, orbitMajorant Δ L i x u y) = (∫ p : Point 2 × Config 2 n, f p.1 * g p.2) at hp
  rw [hp, Measure.volume_eq_prod, integral_prod_mul]
  have hv : (∫ w, f w) = (2:ℝ)^3 * volume.real (closedBall (0 : Point 2) 1) * u^3 := by
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    rw [show f = A.indicator (fun _ => (1:ℝ)) from rfl, integral_indicator measurableSet_closedBall,
      setIntegral_const, smul_eq_mul, mul_one, Measure.addHaar_real_closedBall' volume x
      (by positivity), hdim]
    ring
  rw [hv, show g = T.indicator (orderedWeight Δ x) from rfl, integral_indicator hT]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  simp only [orbitCost, Function.comp_apply]
  ring

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
