module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Mass

/-! Uniform bounds for the fixed factor and the first-order error from
moving the marked test to the stress center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Metric

variable {n : ℕ} {f : Fin (n+1) → SpinTest 2} {x : Point 2} {i : Fin (n+1)}
  {l : Fin (n+1) → Fin 2} {y : Config 2 (n+1)} {u v C : ℝ} {j : ℕ}

def Supported (u : ℝ) (f : Fin (n+1) → SpinTest 2) (x : Point 2)
    (i : Fin (n+1)) (y : Config 2 (n+1)) : Prop :=
  Active u x i y ∧ y ∘ i.succAbove ∈ Set.univ.pi (supports f ∘ i.succAbove)

theorem supported_of_fixedFactor (hf : fixedFactor j f x i l y ≠ 0) :
    Supported (shellSize j) f x i y := by
  unfold fixedFactor at hf
  refine ⟨active_of_gate (left_ne_zero_of_mul hf), fun b _ => ?_⟩
  by_contra hn
  have he : f (i.succAbove b) (y (i.succAbove b)) (l (i.succAbove b)) = 0 := by
    erw [image_eq_zero_of_notMem_tsupport (f := ⇑(f (i.succAbove b))) hn]
    rfl
  exact right_ne_zero_of_mul hf (Finset.prod_eq_zero (Finset.mem_univ b) he)

theorem Supported.ball (hs : Supported u f x i y) : y i ∈ closedBall x (2*u) := by
  rw [mem_closedBall, dist_eq_norm]
  exact (UniqueCFT.norm_le_euclidean_radius _).trans hs.1.2

theorem Supported.other (hs : Supported u f x i y) {b : Fin (n+1)} (hb : b ≠ i) :
    y b ∈ supports f b := by
  obtain ⟨c,hc⟩ := (finSuccAboveEquiv i).surjective ⟨b,hb⟩
  have he : i.succAbove c = b := congrArg Subtype.val hc
  rw [← he]
  exact hs.2 c (Set.mem_univ _)

theorem Supported.cell (hs : Supported u f x i y) {b : Fin (n+1)}
    (hb : b ≠ i → radius (y b - x) ≤ v) : y ∈ Contact.cell (supports f) i b x u v := by
  intro k _
  unfold region
  split_ifs with hki hkb
  · subst k
    exact hs.ball
  · subst k
    rw [mem_closedBall, dist_eq_norm]
    exact (UniqueCFT.norm_le_euclidean_radius _).trans (hb hki)
  exact hs.other hki

theorem Supported.majorant (hs : Supported u f x i y) (Δ : ℝ) :
    orbitMajorant Δ (supports f) i x u y = orderedWeight Δ x (y ∘ i.succAbove) := by
  rw [orbitMajorant, Set.indicator_of_mem hs.ball, Set.indicator_of_mem hs.2, one_mul]

structure TestBound (f : Fin (n+1) → SpinTest 2) (C : ℝ) : Prop where
  pos : 0 < C
  bounded : ∀ i x l, |f i x l| ≤ C
  lipschitz : ∀ i x y l, |f i x l - f i y l| ≤ C * ‖x - y‖

theorem test_bound (f : Fin (n+1) → SpinTest 2) : ∃ C : ℝ, TestBound f C := by
  obtain ⟨C,hC,hf,hl⟩ := Fixed.Construction.ContactGrid.test_lipschitz f
  exact ⟨C,hC,hf,hl⟩

theorem TestBound.fixed (hf : TestBound f C) (j : ℕ) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) :
    |fixedFactor j f x i l y| ≤ C^n := by
  rw [fixedFactor, abs_mul, Finset.abs_prod, abs_of_nonneg (gate_mem _ _ _ _).1]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (gate_mem _ _ _ _).2).trans ?_
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun b _ => abs_nonneg (f (i.succAbove b) (y (i.succAbove b)) (l (i.succAbove b))))
    (fun b _ => hf.bounded (i.succAbove b) (y (i.succAbove b)) (l (i.succAbove b)))

theorem TestBound.full (hf : TestBound f C) (j : ℕ) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) :
    |factor j f x i l y| ≤ C^(n+1) := by
  rw [factor, abs_mul, pow_succ]
  exact mul_le_mul (hf.fixed _ _ _ _ _) (hf.bounded _ _ _) (abs_nonneg _) (pow_nonneg hf.pos.le _)

theorem TestBound.frozen (hf : TestBound f C) (j : ℕ) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) :
    |Contact.frozen j f x i l y| ≤ C^(n+1) := by
  rw [Contact.frozen, abs_mul, pow_succ]
  exact mul_le_mul (hf.fixed _ _ _ _ _) (hf.bounded _ _ _) (abs_nonneg _) (pow_nonneg hf.pos.le _)

theorem TestBound.error (hf : TestBound f C) (j : ℕ) (l : Fin (n+1) → Fin 2)
    (ha : Active u x i y) :
    |factor j f x i l y - Contact.frozen j f x i l y| ≤ C^(n+1) * (2*u) := by
  rw [factor, Contact.frozen, ← mul_sub, abs_mul, pow_succ, mul_assoc]
  exact mul_le_mul (hf.fixed _ _ _ _ _)
    ((hf.lipschitz i _ _ _).trans (mul_le_mul_of_nonneg_left
      ((UniqueCFT.norm_le_euclidean_radius _).trans ha.2) hf.pos.le))
    (abs_nonneg _) (pow_nonneg hf.pos.le _)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
