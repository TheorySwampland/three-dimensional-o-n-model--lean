module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Kernel
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Contract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Statement

/-! The alternating path of two superposed tensor matchings, dimer-hit/color-wick.md and
plateau/affinity.md (5). Exchanging the two copies at the active slot moves the difference
of the two tables to the next slot of a path, with the opposite sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open FixedCenter.Large.Wick (matching matching_insert)
open Stiffness.Predict (matching_congr)


variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A bilinear form on tensors, invariant under the exchange of the arguments on any set
of slots and of norm at most one, color-wick.md (7). -/
structure Twist (B : (ι → κ) → (ι → κ) → ℂ) : Prop where
  symm : ∀ (W : Finset ι) α β, B (mix W α β) (mix W β α) = B α β
  bound : ∀ X Y : (ι → κ) → ℂ, ‖∑ p : (ι → κ) × (ι → κ), B p.1 p.2 * (X p.1 * Y p.2)‖ ≤
    √(∑ α, ‖X α‖ ^ 2) * √(∑ β, ‖Y β‖ ^ 2)

/-- The value of the form on a kernel. -/
def form (B Z : (ι → κ) → (ι → κ) → ℂ) : ℂ :=
  ∑ p : (ι → κ) × (ι → κ), B p.1 p.2 * Z p.1 p.2

theorem Twist.form_swap {B : (ι → κ) → (ι → κ) → ℂ} (h : Twist B) (W : Finset ι)
    (Z : (ι → κ) → (ι → κ) → ℂ) :
    form B (fun α β => Z (mix W α β) (mix W β α)) = form B Z := by
  rw [form, form, ← (exchange W).sum_comp]
  exact Finset.sum_congr rfl fun p _ => by
    simp only [exchange, Equiv.coe_fn_mk, h.symm, mix_mix]

/-- The tensor of all matchings of `T` with pair tensors `Q` and free vectors `x`. -/
def tensor (Q : ι → ι → κ → κ → ℂ) (x : ι → κ → ℂ) (T : Finset ι) (α : ι → κ) : ℂ :=
  matching (fun k => x k (α k)) (fun i j => Q i j (α i) (α j)) T

variable {Q : ι → ι → κ → κ → ℂ} {x y : ι → κ → ℂ}

omit [Fintype ι] [Fintype κ] in
theorem tensor_reads (T : Finset ι) : Reads T (tensor Q x T) := fun α β h =>
  matching_congr (fun i hi => by rw [h i hi]) fun i hi j hj _ => by rw [h i hi, h j hj]

omit [Fintype ι] [Fintype κ] in
theorem tensor_insert (hQ : ∀ i j c d, Q i j c d = Q j i d c) {T : Finset ι} {k : ι} (hk : k ∉ T)
    (α : ι → κ) : tensor Q x (insert k T) α = x k (α k) * tensor Q x T α +
      ∑ j ∈ T, Q k j (α k) (α j) * tensor Q x (T.erase j) α :=
  matching_insert (fun i j => hQ i j _ _) hk

/-- The part of a path already traversed, with the active slot `k`. After an exchange it
is the product of two tensors, one on all its slots and one on the slots before `k`. -/
structure Good (O : Finset ι) (k : ι) (c : ℝ) (z : (ι → κ) → (ι → κ) → ℂ) : Prop where
  left : ∀ β, Reads (insert k O) fun α => z α β
  right : ∀ α, Reads (insert k O) (z α)
  split : ∃ (W : Finset ι) (f g : (ι → κ) → ℂ), W ⊆ O ∧ Reads (insert k O) f ∧ Reads O g ∧
    size (insert k O) f * size O g ≤ c ^ 2 ∧ ∀ α β, z (mix W α β) (mix W β α) = f α * g β

theorem Good.step [DecidableEq κ] [Nonempty κ] {O : Finset ι} {j k : ι} {c q : ℝ}
    {z : (ι → κ) → (ι → κ) → ℂ} (h : Good O k c z) (hk : k ∉ O) (hj : j ∉ insert k O)
    {P : κ → κ → ℂ} (hP : ∑ c, ∑ d, ‖P c d‖ ^ 2 ≤ q ^ 2) :
    Good (insert k O) j (c * q) fun α β => z α β * P (β k) (α j) := by
  obtain ⟨W, f, g, hW, hf, hg, hs, he⟩ := h.split
  have hkj : k ≠ j := fun hh => hj (hh ▸ Finset.mem_insert_self k O)
  have hkW : k ∉ W := fun hh => hk (hW hh)
  refine ⟨fun β α α' hh => ?_, fun α β β' hh => ?_, insert k O \ W, fun α => g α * P (α k) (α j), f,
    Finset.sdiff_subset, ?_, hf, ?_, fun α β => ?_⟩
  · simp only [h.left β α α' fun i hi => hh i (Finset.mem_insert_of_mem hi),
      hh j (Finset.mem_insert_self j _)]
  · simp only [h.right α β β' fun i hi => hh i (Finset.mem_insert_of_mem hi),
      hh k (Finset.mem_insert_of_mem (Finset.mem_insert_self k O))]
  · intro α α' hh
    simp only [hg α α' fun i hi => hh i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)),
      hh j (Finset.mem_insert_self j _),
      hh k (Finset.mem_insert_of_mem (Finset.mem_insert_self k O))]
  · have hd : Disjoint O {k, j} := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨hk, fun hh => hj (Finset.mem_insert_of_mem hh)⟩
    have hu : insert j (insert k O) = O ∪ {k, j} := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have hr : Reads {k, j} fun α : ι → κ => P (α k) (α j) := fun α α' hh => by
      simp only [hh k (by simp), hh j (by simp)]
    rw [hu, size_mul hd hg hr, size_double hkj, mul_pow, mul_right_comm, mul_comm (size O g)]
    exact mul_le_mul hs hP (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (sq_nonneg c)
  · have e1 : ∀ α β : ι → κ, ∀ i ∈ insert k O, mix (insert k O \ W) α β i = mix W β α i := by
      intro α β i hi
      by_cases hw : i ∈ W
      · rw [mix_mem hw, mix_not fun hh => (Finset.mem_sdiff.mp hh).2 hw]
      · rw [mix_not hw, mix_mem (Finset.mem_sdiff.mpr ⟨hi, hw⟩)]
    have e2 : z (mix (insert k O \ W) α β) (mix (insert k O \ W) β α) = f β * g α := by
      rw [← he β α]
      exact (h.left _ _ _ (e1 α β)).trans (h.right _ _ _ (e1 β α))
    simp only [e2, mix_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self k O, hkW⟩),
      mix_not fun hh => hj (Finset.mem_sdiff.mp hh).1]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
