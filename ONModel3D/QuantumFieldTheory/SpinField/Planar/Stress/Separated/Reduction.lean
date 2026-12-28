module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word

/-!
# Recovery of all allowed widths

On the common subsequence from the width dichotomy, expand the word at
each tensor slot. The old and new scalars have the same limits and all
component words have limits by the restricted moving-center hypothesis.
The compactness criterion then supplies uniform convergence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

/-- Non-tensor slots have no width dependence. -/
def slotWidth : Slot → Part → Width
  | .tensor _ W => W
  | _ => fun _ => .reference

/-- Require limits along moving centers only for constant calibrated widths,
growing widths and reference templates. -/
def BasicSeparated (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (K : Correlations) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ (n : ℕ) (s : Fin n → Slot),
    (∀ i, Allowed D a (s i)) → (∀ i c, BasicWidth (slotWidth (s i) c)) →
      AlongCenters ν Δ B z D K a s

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {K : Correlations} {a : ℕ → Spacing} {n : ℕ} {s : Fin n → Slot}

theorem fits_slotWidth {s : Slot} (hs : Allowed D a s) (c : Part) :
    Fits D a (slotWidth s c) := by
  cases s with
  | tensor A W => exact hs.2 c
  | _ => trivial

private def withWidth (s : Slot) (V : Part → Width) : Slot :=
  match s with
  | .tensor A _ => .tensor A V
  | _ => s

private theorem allowed_withWidth {s : Slot} {b : ℕ → Spacing} {V : Part → Width}
    (hs : Allowed D a s) (hV : ∀ c, Fits D b (V c)) : Allowed D b (withWidth s V) := by
  cases s with
  | tensor A W => exact ⟨hs.1, hV⟩
  | _ => exact hs

private theorem basic_withWidth (s : Slot) {V : Part → Width} (hV : ∀ c, BasicWidth (V c))
    (c : Part) : BasicWidth (slotWidth (withWidth s V) c) := by
  cases s with
  | tensor A W => exact hV c
  | _ => trivial

private theorem slotWidth_part (s : Slot) (b : Bool) : slotWidth (slotPart s b) = slotWidth s := by
  cases s <;> rfl

private theorem coefficient_withWidth (D : Calibration) (s : Slot) (V : Part → Width) :
    coefficient D (withWidth s V) = coefficient D s := by
  cases s <;> rfl

private theorem label_withWidth (s : Fin n → Slot) (V : Fin n → Part → Width) :
    label ∘ (fun i => withWidth (s i) (V i)) = label ∘ s := by
  funext i
  simp only [Function.comp_apply]
  cases s i <;> rfl

private def widthWeight (s : Slot) (r : Part → ℕ → ℝ) (k : ℕ) (b : Bool) : ℝ :=
  match s with
  | .tensor _ _ => r (if b then .shear else .diagonal) k
  | _ => slotWeight s b

private theorem tendsto_widthWeight (s : Slot) (V : Part → Width) {r : Part → ℕ → ℝ}
    (ht : ∀ c, Tendsto (r c) atTop (𝓝 1)) (b : Bool) :
    Tendsto (fun k => widthWeight s r k b) atTop (𝓝 (slotWeight (withWidth s V) b)) := by
  cases s with
  | tensor A W => exact ht _
  | _ => exact tendsto_const_nhds

private theorem reading_width_expansion (s : Slot) (V : Part → Width) {r : Part → ℕ → ℝ}
    {a : Spacing} {j k : ℕ} (hr : ∀ c A,
      readPart Δ B z D a j A c (slotWidth s c) = r c k • readPart Δ B z D a k A c (V c))
    (σ : SpinConfiguration 2) :
    reading Δ B z D a j s σ =
      ∑ b : Bool, widthWeight s r k b * reading Δ B z D a k (slotPart (withWidth s V) b) σ := by
  cases s with
  | tensor A W =>
    simp only [slotWidth] at hr
    rw [Fintype.sum_bool, add_comm]
    simp only [reading, withWidth, slotPart, widthWeight, Bool.false_eq_true, ite_false,
      ite_true, readTensor_component]
    rw [readTensor, hr, hr]
    rfl
  | _ => simp [reading, widthWeight, withWidth, slotPart, slotWeight]

private theorem width_expansion (ρ : ℕ → ℕ) (s : Fin n → Slot) (V : Fin n → Part → Width)
    (r : Fin n → Part → ℕ → ℝ)
    (hv : ∀ i, Allowed D (a ∘ ρ) (withWidth (s i) (V i)))
    (hr : ∀ i c k A, readPart Δ B z D (a (ρ k)) (ρ k) A c (slotWidth (s i) c) =
        r i c k • readPart Δ B z D (a (ρ k)) k A c (V i c))
    (k : ℕ) (I : List (Fin n × Fin 3)) (x : Fin n → Site) :
    differences (a (ρ k)) I (word ν Δ B z D (a (ρ k)) (ρ k) s) x =
      ∑ b : Fin n → Bool, (∏ i, widthWeight (s i) (r i) k (b i)) *
        differences (a (ρ k)) I (word ν Δ B z D (a (ρ k)) k
          (fun i => slotPart (withWidth (s i) (V i)) (b i))) x := by
  rw [← word_reindexSlot ρ k]
  refine differences_word_expansion ν Δ B z (a (ρ k)) k
    (fun i => slotPart (withWidth (s i) (V i))) (fun i => widthWeight (s i) (r i) k) ?_
    (fun b => integrable_word_product ν Δ B z (fun i => allowed_slotPart (hv i) (b i)) k) I x
  intro i σ
  rw [Function.comp_apply, reading_reindexSlot]
  exact reading_width_expansion (s i) (V i) (fun c A => hr i c k A) σ

/-- Each calibrated schedule is either fixed or growing after a common
subsequence. Passing along that subsequence recovers the limit of every
allowed word, without requiring the widths to grow at a prescribed rate. -/
theorem alongCenters_of_basic (hD : Calibrated ν Δ B z D) (h : BasicSeparated ν Δ B z D K)
    (ha : Vanishing a) (hs : ∀ i, Allowed D a (s i)) :
    AlongCenters ν Δ B z D K a s := by
  intro I x y hy hx
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, V, r, hV, hB, ht, he⟩ := exists_width_subseq hD (slotWidth ∘ s)
    (fun i => fits_slotWidth (hs i)) hφ
  let ρ := φ ∘ ψ
  have hρ : Tendsto ρ atTop atTop := hφ.comp hψ.tendsto_atTop
  let t := fun i => withWidth (s i) (V i)
  have htA : ∀ i, Allowed D (a ∘ ρ) (t i) := fun i => allowed_withWidth (hs i) (hV i)
  have htB : ∀ i c, BasicWidth (slotWidth (t i) c) := fun i => basic_withWidth (s i) (hB i)
  have hlim := h (a ∘ ρ) (ha.comp hρ) n t htA htB I (x ∘ ρ) y hy (hx.comp hρ)
  let u := fun (b : Fin n → Bool) i => slotPart (t i) (b i)
  have hu (b : Fin n → Bool) : AlongCenters ν Δ B z D K (a ∘ ρ) (u b) := by
    refine h (a ∘ ρ) (ha.comp hρ) n (u b) (fun i => allowed_slotPart (htA i) (b i)) ?_
    intro i c
    rw [show u b i = slotPart (t i) (b i) from rfl, slotWidth_part]
    exact htB i c
  let e := fun (b : Fin n → Bool) k =>
    (∏ i, widthWeight (s i) (r i) k (b i)) - ∏ i, slotWeight (t i) (b i)
  have he0 (b : Fin n → Bool) : Tendsto (e b) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_finsetProd Finset.univ fun i _ =>
      tendsto_widthWeight (s i) (V i) (ht i) (b i))
  have hsum := tendsto_finsetSum Finset.univ fun b _ =>
    (he0 b).mul (hu b I (x ∘ ρ) y hy (hx.comp hρ))
  have htotal := hsum.add hlim
  simp only [zero_mul, Finset.sum_const_zero, zero_add, t, coefficient_withWidth,
    label_withWidth] at htotal
  refine ⟨ψ, htotal.congr ?_⟩
  intro k
  refine Eq.trans ?_ (width_expansion (a := a) ρ s V r htA he k I (x (ρ k))).symm
  rw [differences_word_split ν Δ B z htA k I]
  simp only [e, u, t, sub_mul, Finset.sum_sub_distrib, sub_add_cancel, Function.comp_apply]

/-- Full compact-uniform separation, including every bounded or oscillating
calibrated schedule, follows from the basic moving-center tests. -/
theorem separated_of_basic (hD : Calibrated ν Δ B z D)
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : BasicSeparated ν Δ B z D K) (ha : Vanishing a) : Separated ν Δ B z D K a :=
  separated_of_alongCenters hK (fun _ hb _ _ hs => alongCenters_of_basic hD h hb hs) ha

/-- This reduction retains all information in the separated lattice target. -/
theorem separated_iff_basic (hD : Calibrated ν Δ B z D)
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x}) :
    (∀ a : ℕ → Spacing, Vanishing a → Separated ν Δ B z D K a) ↔ BasicSeparated ν Δ B z D K :=
  ⟨fun h a ha _ _ hs _ => alongCenters_of_separated hK (h a ha) hs,
    fun h _ => separated_of_basic hD hK h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
