module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# Separated differences along moving centers

The physical locations of a word may converge to any configuration of
distinct points. Conversely these sequence tests recover the uniform
estimate on each compact set. The width schedule must be reindexed with
the mesh before applying a sequence test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

/-- Follow a width prescription on the selected indices. -/
def reindexWidth (φ : ℕ → ℕ) : Width → Width
  | .reference => .reference
  | .growing R => .growing (R ∘ φ)
  | .calibrated R => .calibrated (R ∘ φ)

/-- Only tensor slots carry width schedules. -/
def reindexSlot (φ : ℕ → ℕ) : Slot → Slot
  | .tensor A W => .tensor A (reindexWidth φ ∘ W)
  | s => s

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {K : Correlations} {a : ℕ → Spacing} {n : ℕ} {φ : ℕ → ℕ}

theorem fits_reindexWidth {W : Width} (hW : Fits D a W) (hφ : Tendsto φ atTop atTop) :
    Fits D (a ∘ φ) (reindexWidth φ W) := by
  cases W with
  | reference => trivial
  | growing R => exact ⟨hW.1.comp hφ, hW.2.comp hφ⟩
  | calibrated R => exact ⟨hφ.eventually hW.1, hW.2.comp hφ⟩

theorem allowed_reindexSlot {s : Slot} (hs : Allowed D a s) (hφ : Tendsto φ atTop atTop) :
    Allowed D (a ∘ φ) (reindexSlot φ s) := by
  cases s with
  | tensor A W => exact ⟨hs.1, fun c => fits_reindexWidth (hs.2 c) hφ⟩
  | _ => exact hs

theorem readPart_reindexWidth (φ : ℕ → ℕ) (k : ℕ) (b : Spacing)
    (A : Tensor) (c : Part) (W : Width) :
    readPart Δ B z D b k A c (reindexWidth φ W) = readPart Δ B z D b (φ k) A c W := by
  cases W <;> rfl

theorem reading_reindexSlot (φ : ℕ → ℕ) (k : ℕ) (b : Spacing) (s : Slot) :
    reading Δ B z D b k (reindexSlot φ s) = reading Δ B z D b (φ k) s := by
  cases s with
  | tensor A W =>
    simp only [reindexSlot, reading, readTensor, Function.comp_apply, readPart_reindexWidth]
  | _ => rfl

theorem word_reindexSlot (φ : ℕ → ℕ) (k : ℕ) (b : Spacing) (s : Fin n → Slot) :
    word ν Δ B z D b k (reindexSlot φ ∘ s) = word ν Δ B z D b (φ k) s := by
  funext x
  simp only [word, Function.comp_apply, reading_reindexSlot]

theorem coefficient_reindexSlot (D : Calibration) (φ : ℕ → ℕ) (s : Slot) :
    coefficient D (reindexSlot φ s) = coefficient D s := by
  cases s <;> rfl

theorem label_reindexSlot (φ : ℕ → ℕ) (s : Fin n → Slot) :
    label ∘ (reindexSlot φ ∘ s) = label ∘ s := by
  funext i
  simp only [Function.comp_apply]
  cases s i <;> rfl

/-- A difference list evaluated along moving lattice centers tends to the
corresponding continuum derivative at the limiting configuration. -/
def AlongCenters (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (K : Correlations) (a : ℕ → Spacing)
    (s : Fin n → Slot) : Prop :=
  ∀ (I : List (Fin n × Fin 3)) (x : ℕ → Fin n → Site) (y : Config 2 n),
    Function.Injective y → Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) →
      Tendsto (fun k => differences (a k) I (word ν Δ B z D (a k) k s) (x k)) atTop
        (𝓝 ((∏ i, coefficient D (s i)) * derivatives I (K n (label ∘ s)) y))

private theorem tendsto_continuum_derivatives
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (u : Fin n → Label) (I : List (Fin n × Fin 3)) {Y : ℕ → Config 2 n}
    {y : Config 2 n} (hy : Function.Injective y) (hY : Tendsto Y atTop (𝓝 y)) (c : ℝ) :
    Tendsto (fun k => c * derivatives I (K n u) (Y k)) atTop (𝓝 (c * derivatives I (K n u) y)) :=
  (((contDiffOn_derivatives (hK n u) I).continuousOn.continuousAt
    ((isOpen_injective_config n).mem_nhds hy)).tendsto.comp hY).const_mul c

theorem alongCenters_of_separated
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : Separated ν Δ B z D K a) {s : Fin n → Slot} (hs : ∀ i, Allowed D a (s i)) :
    AlongCenters ν Δ B z D K a s := by
  intro I x y hy hx
  obtain ⟨L, hL, hm, hu⟩ := exists_compact_subset (isOpen_injective_config n) hy
  have hp : Tendsto (fun k => (k, x k)) atTop (meshFilter a L) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,
      tendsto_principal.mpr (hx.eventually (mem_interior_iff_mem_nhds.mp hm))⟩
  have he := (tendsto_meshError h hs I hL (fun _ h' => hu h')).comp hp
  have ht := he.add
    (tendsto_continuum_derivatives hK (label ∘ s) I hy hx (∏ i, coefficient D (s i)))
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using ht

/-- The uniform conclusion follows from the moving-center test on all
vanishing meshes, using the prescribed widths and any finite difference list. -/
theorem separated_of_alongCenters
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : ∀ b : ℕ → Spacing, Vanishing b → ∀ (m : ℕ) (t : Fin m → Slot),
      (∀ i, Allowed D b (t i)) → AlongCenters ν Δ B z D K b t) (ha : Vanishing a) :
    Separated ν Δ B z D K a := by
  intro n s hs I L hL hi ε hε
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  dsimp only at hbad
  push Not at hbad
  choose x hmem herr using hbad
  obtain ⟨y, hyl, ψ, hψ, hx⟩ := hL.tendsto_subseq
    (x := fun k => position (a (φ k)) ∘ x k) hmem
  have hy := hi y hyl
  have hf := hφ.comp hψ.tendsto_atTop
  have ht := h (a ∘ φ ∘ ψ) (ha.comp hf) n (reindexSlot (φ ∘ ψ) ∘ s)
    (fun i => allowed_reindexSlot (hs i) hf) I (x ∘ ψ) y hy hx
  simp only [label_reindexSlot, word_reindexSlot, Function.comp_apply,
    coefficient_reindexSlot] at ht
  have he := ht.sub
    (tendsto_continuum_derivatives hK (label ∘ s) I hy hx (∏ i, coefficient D (s i)))
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  rw [Real.dist_eq, sub_self, sub_zero] at hk
  exact (herr (ψ k)).not_gt hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
