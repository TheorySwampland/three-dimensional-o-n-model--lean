module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Divergence

/-! # The two conservation laws of the joint family

Current spectators are replaced by magnetic pairs until only spins and
stress tensors remain. In the same way stress spectators are replaced
until only spins and currents remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff


variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ}

/-- The labels of the family of spins and stress tensors. -/
def tensorLabel : Fin 2 ⊕ Frame 2 → Label :=
  Sum.map (fun b => (.inl (Pi.single b 1) : Current.Label)) id

/-- The labels of the joint family with the current as the last summand. -/
def currentLabel : CurrentLabel 2 (Current.SpinVector ⊕ Frame 2) Unit → Label
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr A) => .inr A
  | .inr j => .inl (.inr j)

theorem tensor_base (hs : IsSplit Δ Bj Bt P Q G) (hQ : Q.IsConservedTraceless) (b : Fin 3)
    (u : Fin n → Fin 2 ⊕ Frame 2) :
    Divergence G (fun j => .inr (Matrix.single j b 1)) n (tensorLabel ∘ u) := by
  intro x hx
  have h := (hQ (n+1) (Fin.cons (.inr 0) u) x hx 0).2.2.2 b
  simp only [Fin.update_cons_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  have he : ∀ y : Config 2 (n+1), Injective y →
      G (n+1) (Fin.cons (.inr (Matrix.single j b 1)) (tensorLabel ∘ u)) y =
        Q (n+1) (Fin.cons (.inr (Matrix.single j b 1)) u) y := by
    intro y hy
    have ht := hs.tensors (n+1) (Fin.cons (.inr (Matrix.single j b 1)) u) y hy
    change G (n+1) (tensorLabel ∘ Fin.cons (.inr (Matrix.single j b 1)) u) y = _ at ht
    rwa [Fin.comp_cons] at ht
  rw [← fderiv_insert_congr he hx 0]
  exact (fderiv_insert hs _ hx 0 (axis j)).symm

/-- The stress tensor is conserved against currents as well. -/
theorem tensor_divergence (hs : IsSplit Δ Bj Bt P Q G) (hQ : Q.IsConservedTraceless) (b : Fin 3) :
    ∀ n l, Divergence G (fun j => .inr (Matrix.single j b 1)) n l := by
  refine word_induction (fun s => s ∈ Set.range tensorLabel) _ (fun n l hl => ?_)
    (fun n l π h => divergence_permute hs l π h) fun n l s hb h₁ h₂ => ?_
  · choose u hu using hl
    rw [show l = tensorLabel ∘ u from funext fun i => (hu i).symm]
    exact tensor_base hs hQ b u
  · rcases s with (v | ⟨a, v⟩) | A
    · exact divergence_expand hs (spin_expands hs v) l fun i => h₁ _ ⟨.inl i, rfl⟩
    · refine divergence_expand hs (axial_expands hs v) l fun k => ?_
      exact divergence_split hs (pair_splits hs (Stress.WardFlux.Chart.radius_axis k) (Stress.WardFlux.Chart.axis_ne k)) l
        fun i => h₂ _ _ ⟨.inl _, rfl⟩ ⟨.inl _, rfl⟩
    · exact (hb ⟨.inr A, rfl⟩).elim

/-- Linearity, symmetry, tracelessness and conservation of the stress
tensor hold in the presence of spins, currents and further stress tensors. -/
theorem stress_conserved (hs : IsSplit Δ Bj Bt P Q G) (hQ : Q.IsConservedTraceless) :
    ScalarStressKernel.IsConservedTraceless G := by
  intro n l x hx i
  refine ⟨?_, fun A => ?_, ?_, fun b =>
    divergence_slot hs (tensor_divergence hs hQ b) l hx i⟩
  · simp only [update_eq_self]
    exact hs.tensorLinear n l x hx i
  · simp only [update_eq_self]
    exact (hs.tensorReduced n l x hx i).1 A
  · simp only [update_eq_self]
    exact (hs.tensorReduced n l x hx i).2

theorem current_base (hs : IsSplit Δ Bj Bt P Q G) (hP : ScalarCurrentKernel.IsConserved P)
    (u : Fin n → Current.Label) :
    Divergence G (fun j => axial (axis j)) n (.inl ∘ u) := by
  intro x hx
  have h := (hP (n+1) (Fin.cons (.inr ((), 0)) u) x hx 0 ()).2
  simp only [Fin.update_cons_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  have he : ∀ y : Config 2 (n+1), Injective y →
      G (n+1) (Fin.cons (axial (axis j)) (.inl ∘ u)) y =
        P (n+1) (Fin.cons (.inr ((), axis j)) u) y := by
    intro y hy
    have ht := hs.currents (n+1) (Fin.cons (.inr ((), axis j)) u) y hy
    change G (n+1) (Sum.inl ∘ Fin.cons (.inr ((), axis j)) u) y = _ at ht
    rwa [Fin.comp_cons] at ht
  rw [← fderiv_insert_congr he hx 0]
  exact (fderiv_insert hs _ hx 0 (axis j)).symm

/-- The current is conserved against stress tensors as well. -/
theorem current_divergence (hs : IsSplit Δ Bj Bt P Q G) (hP : ScalarCurrentKernel.IsConserved P) :
    ∀ n l, Divergence G (fun j => axial (axis j)) n l := by
  refine word_induction (fun s => s ∈ Set.range Sum.inl) _ (fun n l hl => ?_)
    (fun n l π h => divergence_permute hs l π h) fun n l s hb _ h₂ => ?_
  · choose u hu using hl
    rw [show l = Sum.inl ∘ u from funext fun i => (hu i).symm]
    exact current_base hs hP u
  · rcases s with s | A
    · exact (hb ⟨s, rfl⟩).elim
    · exact divergence_split hs (tensor_splits hs A) l fun i => h₂ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩

/-- Linearity and conservation of the current hold in the presence of
spins, stress tensors and further currents. -/
theorem slots_conserved (hs : IsSplit Δ Bj Bt P Q G) (hP : ScalarCurrentKernel.IsConserved P) :
    ScalarCurrentKernel.IsConserved (CurrentStressKernel.currentSlots G) := by
  intro n l x hx i a
  have hc (l : Fin n → CurrentLabel 2 (Current.SpinVector ⊕ Frame 2) Unit) :
      CurrentStressKernel.currentSlots G n l = G n (currentLabel ∘ l) := by
    refine congrArg (G n) (funext fun k => ?_)
    change _ = currentLabel (l k)
    rcases l k with (v | A) | j <;> rfl
  have he (v : Point 2) (y : Config 2 n) :
      CurrentStressKernel.currentSlots G n (update l i (.inr (a, v))) y =
        G n (update (currentLabel ∘ l) i (axial v)) y := by
    rw [hc, comp_update]
    rfl
  simp only [he]
  refine ⟨?_, divergence_slot hs (current_divergence hs hP) (currentLabel ∘ l) hx i⟩
  simp only [update_eq_self]
  exact hs.currentLinear n (currentLabel ∘ l) x hx i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
