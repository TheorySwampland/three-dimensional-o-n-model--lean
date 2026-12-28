module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Conserved

/-!
# The mixed kernel is conformal

Every separated position can be brought across a plane by a translation
and an inversion. A permutation moves any chosen slot to the front.
This proves conservation in all slots and completes the conformal
properties of the splitting kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open ScalarCurrentKernel (transform dimension)
open StressTensor.Conservation (isolate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}
    {G : Mixed} {l : Fin n → Label} {x : Point 2} {y : Config 2 n}

/-- Conservation in the first slot at all distinct positions. -/
theorem head_conserved (hG : IsVectorKernel G Δ) (l : Fin n → Label)
    (h : Injective (Fin.cons x y : Config 2 (n + 1))) : divergence G l x y = 0 := by
  let e : Config 2 0 := Fin.elim0
  have hsep : QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.IsSeparated
      (Fin.cons x y : Config 2 (n + 1)) e := by
    refine Fin.append_injective_iff.mpr ⟨h, fun i => i.elim0, fun _ j => j.elim0⟩
  obtain ⟨a, b, hx, hy, -, hn, hp, -⟩ := isolate hsep
  have shift {n : ℕ} {u : Point 2} {w : Config 2 n}
      (hu : Injective (Fin.cons u w : Config 2 (n + 1))) (a : Point 2) :
      Injective (Fin.cons (u + a) fun j => w j + a : Config 2 (n + 1)) := by
    have he : (Fin.cons (u + a) fun j => w j + a : Config 2 (n + 1)) =
        fun k => (Fin.cons u w : Config 2 (n + 1)) k + a := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    rw [he]
    exact fun i j hij => hu (add_right_cancel hij)
  have h₁ := shift h a
  have hall : ∀ k, (Fin.cons (x + a) fun j => y j + a : Config 2 (n + 1)) k ≠ 0 :=
    Fin.cases hx hy
  have h₂ : Injective (Fin.cons (inversion (x + a)) fun j => inversion (y j + a) :
      Config 2 (n + 1)) := by
    have he : (Fin.cons (inversion (x + a)) fun j => inversion (y j + a) : Config 2 (n + 1)) =
        fun k => inversion ((Fin.cons (x + a) fun j => y j + a : Config 2 (n + 1)) k) := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    rw [he]
    exact inversion_injective h₁ hall
  rw [← divergence_translate hG l h a]
  refine divergence_inversion hG l h₁ hx hy ?_
  rw [← divergence_translate hG _ h₂ b]
  exact plane_conserved hG _ hn (Fin.cons_injective_iff.mp (shift h₂ b)).2 hp

/-- Bring one slot to the front. -/
theorem slot_front {α : Type*} (f : Fin (n + 1) → α) (j : Fin (n + 1)) :
    f ∘ j.cycleRange.symm = Fin.cons (f j) (f ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [Function.comp_apply, Fin.cycleRange_symm_zero, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cycleRange_symm_succ, Fin.cons_succ]

/-- A linear, covariant and reflection positive vector of dimension two
is conserved at every insertion. -/
theorem conserved (hG : IsVectorKernel G Δ) : ScalarCurrentKernel.IsConserved G := by
  intro n l x hx i a
  refine ⟨?_, ?_⟩
  · have h := hG.linear n l x hx i
    simpa only [update_eq_self] using h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  let r := l ∘ i.succAbove
  let y := x ∘ i.succAbove
  have hf (w : Label) : update l i w ∘ i.cycleRange.symm = Fin.cons w r := by
    rw [slot_front, update_self]
    congr 1
    exact update_comp_eq_of_forall_ne _ _ fun k => Fin.succAbove_ne i k
  have hp (u : Point 2) : update x i u ∘ i.cycleRange.symm = Fin.cons u y := by
    rw [slot_front, update_self]
    congr 1
    exact update_comp_eq_of_forall_ne _ _ fun k => Fin.succAbove_ne i k
  have hd : Injective (Fin.cons (x i) y : Config 2 (n + 1)) := by
    have he := hp (x i)
    rw [update_eq_self] at he
    rw [← he]
    exact hx.comp (Equiv.injective _)
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (head_conserved hG r hd)
  refine congrArg (fun T : Point 2 →L[ℝ] ℝ => T (axis j)) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [head_open hd] with u hu
  have hinj : Injective (update x i u) := by
    have hc : Injective (update x i u ∘ i.cycleRange.symm) := by rw [hp]; exact hu
    exact (Equiv.injective_comp i.cycleRange.symm _).mp hc
  have hs := hG.primary.permutation (n + 1) (update l i (.inr (a, axis j))) _ hinj
    i.cycleRange.symm
  rw [hf, hp] at hs
  exact hs.symm

theorem kernel_vector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    IsVectorKernel (kernel K Δ B) Δ where
  primary := kernel_primary hν hS h ht B
  linear _ l x _ i := (kernel_multi K Δ B x).vector_linear l i

/-- The splitting kernel is a conformal family of spins and conserved
currents. The value of B is not restricted. -/
theorem kernel_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    ScalarCurrentKernel.IsConformal (kernel K Δ B) (fun _ => Δ) where
  correlations := kernel_primary hν hS h ht B
  conserved := conserved (kernel_vector hν hS h ht B)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
