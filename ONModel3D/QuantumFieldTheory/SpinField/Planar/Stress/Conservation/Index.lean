module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-! Group all remaining stress insertions before the magnetic insertions.
The distinguished slot is retained even when its original label was a
spin, as required by the update in the divergence clause. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Conservation

open Filter ScalarStressKernel
open scoped ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Geometry.Color (labels)

variable {n k m : ℕ}

/-- An arbitrary distinguished slot and the remaining colored word in
the order used by the mixed-kernel conservation theorem. -/
theorem order (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) (i : Fin n) :
    ∃ (k m : ℕ) (e : Fin (k + 1 + m) ≃ Fin n) (p : Config 2 k) (q : Config 2 m)
        (A : Fin k → Tensor) (c : ℕ → Fin 2),
      (∀ u : Point 2, Function.update x i u ∘ e = Fin.append (Fin.cons u p) q) ∧
      (∀ D : Tensor, Function.update l i (.inr D) ∘ e = labels c m (Fin.cons D A)) := by
  classical
  let P := {j : Fin n // j ≠ i ∧ (l j).isRight}
  let Q := {j : Fin n // j ≠ i ∧ (l j).isLeft}
  let k := Fintype.card P
  let m := Fintype.card Q
  let a : Fin k ≃ P := (Fintype.equivFin P).symm
  let b : Fin m ≃ Q := (Fintype.equivFin Q).symm
  let u := fun r : Fin k => (a r).val
  let v := fun s : Fin m => (b s).val
  have hu (r : Fin k) : u r ≠ i := (a r).property.1
  have hv (s : Fin m) : v s ≠ i := (b s).property.1
  have hA (r : Fin k) : ∃ D, l (u r) = .inr D := Sum.isRight_iff.mp (a r).property.2
  have hB (s : Fin m) : ∃ t, l (v s) = .inl t := Sum.isLeft_iff.mp (b s).property.2
  choose A ha using hA
  choose B hb using hB
  let c : ℕ → Fin 2 := fun d => if h : d < m then B ⟨d, h⟩ else 0
  have hc (s : Fin m) : c s.val = B s := by simp [c, s.isLt]
  let f := Fin.append (Fin.cons i u) v
  have hinj : Function.Injective f := by
    refine Fin.append_injective_iff.mpr ⟨Fin.cons_injective_iff.mpr
      ⟨fun ⟨r, h⟩ => hu r h, Subtype.val_injective.comp a.injective⟩,
        Subtype.val_injective.comp b.injective, ?_⟩
    intro r s
    cases r using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using (hv s).symm
    | succ r =>
      rw [Fin.cons_succ]
      intro h
      have he := ha r
      rw [h, hb] at he
      contradiction
  have hsurj : Function.Surjective f := by
    intro j
    by_cases hj : j = i
    · refine ⟨Fin.castAdd m (0 : Fin (k + 1)), ?_⟩
      simpa only [f, Fin.append_left, Fin.cons_zero] using hj.symm
    cases hl : l j with
    | inr D =>
      let hj' : P := ⟨j, hj, by simp [hl]⟩
      obtain ⟨r, hr⟩ := a.surjective hj'
      refine ⟨Fin.castAdd m r.succ, ?_⟩
      simp only [f, Fin.append_left, Fin.cons_succ, u, hr]
      rfl
    | inl t =>
      let hj' : Q := ⟨j, hj, by simp [hl]⟩
      obtain ⟨s, hs⟩ := b.surjective hj'
      refine ⟨Fin.natAdd (k + 1) s, ?_⟩
      simp only [f, Fin.append_right, v, hs]
      rfl
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hcoe : (e : Fin (k + 1 + m) → Fin n) = f := rfl
  refine ⟨k, m, e, x ∘ u, x ∘ v, A, c, ?_, ?_⟩
  · intro z
    funext j
    cases j using Fin.addCases with
    | left r =>
      cases r using Fin.cases <;>
        simp [hcoe, f, Function.update_of_ne (hu _)]
    | right s => simp [hcoe, f, Function.update_of_ne (hv s)]
  · intro D
    funext j
    cases j using Fin.addCases with
    | left r =>
      cases r using Fin.cases <;>
        simp [hcoe, f, labels, Function.update_of_ne (hu _), ha]
    | right s => simp [hcoe, f, labels, Function.update_of_ne (hv s), hb, hc]

end Conservation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
