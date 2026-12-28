module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Freeze

/-! The error from freezing the marked leg and the contribution of a
second nearby leg both have a magnetic Wick majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f : Fin (n+1) → SpinTest 2} {x : Point 2} {i : Fin (n+1)}
  {l : Fin (n+1) → Fin 2} {y : Config 2 (n+1)} {u v C P Q : ℝ} {j : ℕ} {a : Mode}

def magneticMajorant (Δ : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1))
    (x : Point 2) (u v : ℝ) (y : Config 2 (n+1)) : ℝ :=
  (2*u) * pairMajorant Δ (supports f) i i x u 1 y +
    ∑ b : Fin n, pairMajorant Δ (supports f) i (i.succAbove b) x u v y

theorem magneticMajorant_nonneg (Δ : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1))
    (x : Point 2) (hu : 0 < u) (v : ℝ) (y : Config 2 (n+1)) :
    0 ≤ magneticMajorant Δ f i x u v y :=
  add_nonneg (mul_nonneg (by positivity) (pairMajorant_nonneg _ _ _ _ _ _ _ _))
    (Finset.sum_nonneg fun _ _ => pairMajorant_nonneg _ _ _ _ _ _ _ _)

theorem Supported.bound_error (hs : Supported u f x i y) (Δ v : ℝ) :
    (2*u) * Small.envelope Δ i y ≤ magneticMajorant Δ f i x u v y := by
  have he : y ∈ Contact.cell (supports f) i i x u 1 := hs.cell (fun hi => (hi rfl).elim)
  unfold magneticMajorant
  refine le_trans ?_ (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => pairMajorant_nonneg _ _ _ _ _ _ _ _))
  rw [pairMajorant, Set.indicator_of_mem he]

theorem Supported.bound_close (hs : Supported u f x i y) (hu : 0 < u)
    (hd : ¬Alone v x i y) (Δ : ℝ) :
    Small.envelope Δ i y ≤ magneticMajorant Δ f i x u v y := by
  unfold Alone at hd
  push Not at hd
  obtain ⟨b,hbi,hb⟩ := hd
  obtain ⟨c,hc⟩ := (finSuccAboveEquiv i).surjective ⟨b,hbi⟩
  have he : i.succAbove c = b := congrArg Subtype.val hc
  have hm : y ∈ Contact.cell (supports f) i (i.succAbove c) x u v := by
    rw [he]
    exact hs.cell (fun _ => hb.le)
  unfold magneticMajorant
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (pairMajorant_nonneg _ _ _ _ _ _ _ _)))
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => pairMajorant_nonneg _ _ _ _ _ _ _ _) (Finset.mem_univ c))
  rw [pairMajorant, Set.indicator_of_mem hm]

def doubleCost (Δ : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) : ℝ :=
  ∑ b : Fin n, cellCost Δ (supports f) i (i.succAbove b)

theorem doubleCost_nonneg (Δ : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) :
    0 ≤ doubleCost Δ f i := Finset.sum_nonneg fun _ _ => cellCost_nonneg _ _ _ _

theorem supports_finite (hf : ∀ b, HasCompactSupport ⇑(f b)) (b : Fin (n+1)) :
    volume (supports f b) ≠ ⊤ := (hf b).measure_lt_top.ne

theorem supports_measurable (hf : ∀ b, HasCompactSupport ⇑(f b)) (b : Fin (n+1)) :
    MeasurableSet (supports f b) := (hf b).measurableSet

theorem magneticMajorant_integral (hΔ : 0 < Δ) (hΔ' : Δ < 3/2)
    (hf : ∀ b, HasCompactSupport ⇑(f b)) (i : Fin (n+1)) (x : Point 2)
    (hu : 0 < u) (hv : 0 < v) (hv' : v ≤ 1) :
    Integrable (magneticMajorant Δ f i x u v) ∧
      (∫ y, magneticMajorant Δ f i x u v y) ≤
        u^3 * (2*u * cellCost Δ (supports f) i i + v^(3-2*Δ) * doubleCost Δ f i) := by
  have hr := supports_finite hf
  have hm := supports_measurable hf
  have h₁ := pairMajorant_integral hΔ hΔ' hr hm hu one_pos le_rfl (i := i) (j := i)
    (fun _ => rfl) x
  have h₂ (b : Fin n) := pairMajorant_integral hΔ hΔ' hr hm hu hv hv' (i := i)
    (j := i.succAbove b) (fun h => (i.succAbove_ne b h.symm).elim) x
  have hsum := integrable_finsetSum Finset.univ fun b _ => (h₂ b).1
  have hc := h₁.1.const_mul (2*u)
  refine ⟨hc.add hsum, ?_⟩
  unfold magneticMajorant
  rw [integral_add hc hsum, integral_const_mul, integral_finsetSum _ (fun b _ => (h₂ b).1)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ 2*u))
    (Finset.sum_le_sum fun b _ => (h₂ b).2)).trans_eq ?_
  rw [Real.one_rpow, doubleCost, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
