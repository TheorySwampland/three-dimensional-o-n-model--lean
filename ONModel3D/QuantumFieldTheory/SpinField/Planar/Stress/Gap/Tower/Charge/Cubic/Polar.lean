module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Multilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel

/-! # Convergence for all symmetric stress polarizations on the common mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Polar

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Shell.Visitor (Schedule physical)
open Magnetic.Realize (Letter)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ}
    {y : Config 2 m} {x : ℕ → Fin m → Site}


theorem basis_limit (hm : Magnetic.Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y))
    (l : Fin m → Fin 2 ⊕ Tensor)
    (hl : ∀ i, ∃ a : Letter, l i = Sum.map id Insertion.pair a) :
    Tendsto (fun j => PointSource.reading ν (family hn hs) l j (x j)) atTop
      (𝓝 (Multiple.kernel ν z Δ B m l y)) := by
  choose q hq using hl
  have he : l = Sum.map id Insertion.pair ∘ q := funext hq
  rw [he]
  refine (hm.moving hν hS h ht hn hs q hy hx).congr fun j => ?_
  apply congrArg (fun U : Fin m → Observable => Transfer.productWord ν U (x j))
  funext i
  simp only [Function.comp_apply]
  cases q i <;> rfl

theorem moving (hm : Magnetic.Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y))
    (l : Fin m → Fin 2 ⊕ Tensor)
    (hA : ∀ i A, l i = .inr A → A.IsSymm) :
    Tendsto (fun j => PointSource.reading ν (family hn hs) l j (x j)) atTop
      (𝓝 (Multiple.kernel ν z Δ B m l y)) := by
  have hg := Multiple.Expansion.kernel_polarized (Multiple.lattice_limit hν hS h B)
    (Multiple.width_limit hν hS h ht B)
  suffices ∀ s : Finset (Fin m), (∀ i ∉ s, ∃ a : Letter, l i = Sum.map id Insertion.pair a) →
      Tendsto (fun j => PointSource.reading ν (family hn hs) l j (x j)) atTop
        (𝓝 (Multiple.kernel ν z Δ B m l y)) from this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing l with
  | empty =>
    intro hl
    exact basis_limit hm hν hS h ht hn hs hy hx l (fun i => hl i (by simp))
  | @insert i s hi ih =>
    intro hl
    cases hli : l i with
    | inl c =>
      refine ih l hA fun j hj => ?_
      by_cases he : j = i
      · subst j
        exact ⟨.inl c,hli⟩
      exact hl _ (by simp [he,hj])
    | inr A =>
      have he := hA i A hli
      have hu (k : Fin 3 × Fin 3) :
          Tendsto (fun j => PointSource.reading ν (family hn hs)
            (Function.update l i (.inr (Insertion.pair k))) j (x j)) atTop
          (𝓝 (Multiple.kernel ν z Δ B m (Function.update l i (.inr (Insertion.pair k))) y)) := by
        apply ih
        · intro j D hD
          by_cases hj : j = i
          · subst j
            rw [Function.update_self,Sum.inr.injEq] at hD
            exact hD ▸ Insertion.pair_symm k
          rw [Function.update_of_ne hj] at hD
          exact hA _ _ hD
        intro j hj
        by_cases hji : j = i
        · subst j
          exact ⟨.inr k,Function.update_self ..⟩
        rw [Function.update_of_ne hji]
        exact hl _ (by simp [hji,hj])
      have hp := (hg m l y hy i).1
      simp only [Function.update_eq_self] at hp
      have hsum := paired hp he
      have ho : Function.update l i (.inr A) = l := by
        rw [← hli,Function.update_eq_self]
      rw [ho] at hsum
      rw [hsum]
      refine (tendsto_finsetSum Finset.univ fun k _ =>
        (hu k).const_mul (A k.1 k.2 / 2)).congr fun j => ?_
      have hj := expand (ν := ν) hn hs l i (x j) j A he
      rw [ho] at hj
      exact hj.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Polar
end
