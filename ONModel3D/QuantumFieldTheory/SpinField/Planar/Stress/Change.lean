module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change.Scale

/-! # Splitting a local stress reading into its two cubic components -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {D : Calibration} {l : Part → ℝ} {a : ℕ → Spacing}

theorem component_symm {A : Tensor} (h : A.IsSymm) (c : Part) :
    (component A c).IsSymm := by
  cases c with
  | diagonal => exact Matrix.isSymm_diagonal _
  | shear => exact h.sub (Matrix.isSymm_diagonal _)

theorem component_same (A : Tensor) (c : Part) :
    component (component A c) c = component A c := by
  cases c <;> simp [component]

theorem component_cross (A : Tensor) {c d : Part} (h : c ≠ d) :
    component (component A c) d = 0 := by
  cases c <;> cases d <;> simp_all [component]

private theorem readPart_zero_of_component (D : Calibration) (Δ B : ℝ)
    (z : Spacing → Spacing) (a : Spacing) (k : ℕ) (A : Tensor) (c : Part) (W : Width)
    (h : component A c = 0) :
    readPart Δ B z D a k A c W = 0 := by
  have ht (R : ℕ+) : template Δ B z R 0 = 0 := by
    funext σ
    simp [template, stress, weight]
  cases W <;> simp [readPart, h, ht]

theorem readTensor_zero (D : Calibration) (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) (W : Part → Width) :
    readTensor Δ B z D a k 0 W = 0 := by
  have hz (c : Part) : readPart Δ B z D a k 0 c (W c) = 0 :=
    readPart_zero_of_component D Δ B z a k 0 c (W c) (by cases c <;> simp [component])
  rw [readTensor, hz, hz, add_zero]

theorem readTensor_component (D : Calibration) (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) (c : Part) :
    readTensor Δ B z D a k (component A c) W = readPart Δ B z D a k A c (W c) := by
  have hz (d : Part) (h : c ≠ d) :
      readPart Δ B z D a k (component A c) d (W d) = 0 :=
    readPart_zero_of_component D Δ B z a k (component A c) d (W d) (component_cross A h)
  have he : readPart Δ B z D a k (component A c) c (W c) =
      readPart Δ B z D a k A c (W c) := by
    simp only [readPart, component_same]
  cases c with
  | diagonal => rw [readTensor, he, hz .shear (by nofun), add_zero]
  | shear => rw [readTensor, he, hz .diagonal (by nofun), zero_add]

theorem readTensor_split (D : Calibration) (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) :
    readTensor Δ B z D a k A W =
      readTensor Δ B z D a k (component A .diagonal) W +
      readTensor Δ B z D a k (component A .shear) W := by
  rw [readTensor_component, readTensor_component]
  rfl

theorem readTensor_change (hD : ∀ c n, 0 < D.factor c n)
    (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) :
    readTensor Δ B z (constantNormalization D l) a k A W =
      partRatio D l a k .diagonal (W .diagonal) • readTensor Δ B z D a k (component A .diagonal) W +
      partRatio D l a k .shear (W .shear) • readTensor Δ B z D a k (component A .shear) W := by
  rw [readTensor_component, readTensor_component, readTensor, readPart_change hD,
    readPart_change hD]

/-- A spin or probe is padded with a zero coefficient for its second term. -/
def slotPart (s : Slot) (b : Bool) : Slot :=
  match s with
  | .tensor A W => .tensor (component A (if b then .shear else .diagonal)) W
  | s => s

def slotWeight (s : Slot) (b : Bool) : ℝ :=
  match s with
  | .tensor _ _ => 1
  | _ => if b then 0 else 1

def slotRatio (D : Calibration) (l : Part → ℝ) (a : Spacing) (k : ℕ)
    (s : Slot) (b : Bool) : ℝ :=
  match s with
  | .tensor _ W =>
    let c : Part := if b then .shear else .diagonal
    partRatio D l a k c (W c)
  | .probe c _ => if b then 0 else D.factor c (resolution a) / l c
  | .spin _ => if b then 0 else 1

theorem allowed_slotPart {s : Slot} (hs : Allowed D a s) (b : Bool) :
    Allowed D a (slotPart s b) := by
  cases s with
  | tensor A W => exact ⟨component_symm hs.1 _, hs.2⟩
  | _ => exact hs

theorem tendsto_slotRatio (hp : ∀ c, 0 < l c)
    (hw : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c)))
    (ha : Vanishing a) {s : Slot} (hs : Allowed D a s) (b : Bool) :
    Tendsto (fun k => slotRatio D l (a k) k s b) atTop (𝓝 (slotWeight s b)) := by
  cases s with
  | tensor A W =>
    exact tendsto_partRatio hp hw ha (if b then .shear else .diagonal) (hs.2 _)
  | spin i => exact tendsto_const_nhds
  | probe c X =>
    cases b with
    | true => exact tendsto_const_nhds
    | false =>
      simpa only [slotRatio, slotWeight, Bool.false_eq_true, ite_false, Function.comp_def,
        div_self (hp c).ne'] using
        ((hw c).comp (tendsto_resolution ha)).div_const (l c)

theorem reading_split (D : Calibration) (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) (s : Slot) (σ : SpinConfiguration 2) :
    reading Δ B z D a k s σ =
      ∑ b : Bool, slotWeight s b * reading Δ B z D a k (slotPart s b) σ := by
  cases s with
  | tensor A W =>
    rw [Fintype.sum_bool, add_comm]
    simpa [reading, slotWeight, slotPart] using congrFun (readTensor_split D Δ B z a k A W) σ
  | _ => simp [slotWeight, slotPart]

theorem reading_change (hD : ∀ c n, 0 < D.factor c n)
    (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (k : ℕ) (s : Slot)
    (σ : SpinConfiguration 2) :
    reading Δ B z (constantNormalization D l) a k s σ =
      ∑ b : Bool, slotRatio D l a k s b * reading Δ B z D a k (slotPart s b) σ := by
  cases s with
  | tensor A W =>
    rw [Fintype.sum_bool, add_comm]
    simpa [reading, slotRatio, slotPart] using
      congrFun (readTensor_change (l := l) hD Δ B z a k A W) σ
  | spin i => simp [reading, slotRatio, slotPart]
  | probe c X =>
    simp [reading, slotRatio, slotPart, multiplier_change hD, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
