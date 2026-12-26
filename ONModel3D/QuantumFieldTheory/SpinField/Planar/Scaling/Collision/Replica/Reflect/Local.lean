module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Mirror

/-! Local observables form an algebra. Reflection exchanges the two closed half-spaces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped ComplexConjugate

namespace Local

variable {S T : Set Site} {F G : Pair → ℂ} {i : Fin 3} {k : ℤ}

theorem of_finite {A : Set Site} (hA : A.Finite) (hAS : A ⊆ S)
    (hF : Continuous F) (hd : ∀ z w : Pair,
      Set.EqOn z.1 w.1 A → Set.EqOn z.2 w.2 A → F z = F w) : Local S F :=
  ⟨hF, A, hA, hAS, hd⟩

theorem mono (hF : Local S F) (h : S ⊆ T) : Local T F := by
  obtain ⟨A, hA, hAS, hd⟩ := hF.support
  exact of_finite hA (hAS.trans h) hF.continuous hd

theorem const (c : ℂ) : Local S (fun _ => c) :=
  of_finite Set.finite_empty (Set.empty_subset _) continuous_const fun _ _ _ _ => rfl

theorem comp (hF : Local S F) {g : ℂ → ℂ} (hg : Continuous g) :
    Local S (fun z => g (F z)) := by
  obtain ⟨A, hA, hAS, hd⟩ := hF.support
  exact of_finite hA hAS (hg.comp hF.continuous) fun z w h₁ h₂ => congrArg g (hd z w h₁ h₂)

private theorem combine (hF : Local S F) (hG : Local S G) (op : ℂ → ℂ → ℂ)
    (hc : Continuous (fun z => op (F z) (G z))) : Local S (fun z => op (F z) (G z)) := by
  obtain ⟨A, hA, hAS, hf⟩ := hF.support
  obtain ⟨B, hB, hBS, hg⟩ := hG.support
  refine of_finite (hA.union hB) (Set.union_subset hAS hBS) hc fun z w h₁ h₂ => ?_
  exact congrArg₂ op (hf z w (h₁.mono Set.subset_union_left) (h₂.mono Set.subset_union_left))
    (hg z w (h₁.mono Set.subset_union_right) (h₂.mono Set.subset_union_right))

theorem add (hF : Local S F) (hG : Local S G) : Local S (fun z => F z + G z) :=
  hF.combine hG (· + ·) (hF.continuous.add hG.continuous)

theorem sub (hF : Local S F) (hG : Local S G) : Local S (fun z => F z - G z) :=
  hF.combine hG (· - ·) (hF.continuous.sub hG.continuous)

theorem mul (hF : Local S F) (hG : Local S G) : Local S (fun z => F z * G z) :=
  hF.combine hG (· * ·) (hF.continuous.mul hG.continuous)

theorem smul (hF : Local S F) (r : ℝ) : Local S (fun z => r • F z) :=
  hF.comp (g := fun x => r • x) (continuous_const_smul r)

theorem «conj» (hF : Local S F) : Local S (fun z => conj (F z)) :=
  hF.comp (g := starRingEnd ℂ) Complex.continuous_conj

theorem sum {J : Type*} (s : Finset J) (f : J → Pair → ℂ) (h : ∀ a ∈ s, Local S (f a)) :
    Local S (fun z => ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod {J : Type*} (s : Finset J) (f : J → Pair → ℂ) (h : ∀ a ∈ s, Local S (f a)) :
    Local S (fun z => ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact const _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mirror_of_mapsTo (hF : Local S F) (h : Set.MapsTo (axisReflection i k) S T) :
    Local T (fun z => F (mirror i k z)) := by
  obtain ⟨A, hA, hAS, hf⟩ := hF.support
  refine of_finite (hA.image (axisReflection i k))
    (Set.image_subset_iff.mpr fun _ hx => h (hAS hx))
    (hF.continuous.comp (continuous_mirror i k)) ?_
  exact fun z w h₁ h₂ => hf _ _ (fun x hx => h₁ ⟨x, hx, rfl⟩) (fun x hx => h₂ ⟨x, hx, rfl⟩)

theorem mirror_above (hF : Local {x | 2 * x i ≤ k} F) :
    Local {x | k ≤ 2 * x i} (fun z => F (mirror i k z)) := by
  apply hF.mirror_of_mapsTo
  intro x hx
  simp only [Set.mem_ofPred_eq, axisReflection, Function.update_self] at hx ⊢
  omega

theorem mirror_below (hF : Local {x | k ≤ 2 * x i} F) :
    Local {x | 2 * x i ≤ k} (fun z => F (mirror i k z)) := by
  apply hF.mirror_of_mapsTo
  intro x hx
  simp only [Set.mem_ofPred_eq, axisReflection, Function.update_self] at hx ⊢
  omega

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect
