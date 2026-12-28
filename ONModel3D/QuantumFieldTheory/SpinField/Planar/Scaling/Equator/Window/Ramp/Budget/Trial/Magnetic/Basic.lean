module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reading
import Mathlib.MeasureTheory.Measure.Count

/-! # Labels and fair signs for a mixed magnetic experiment

The first component of a magnetic label distinguishes independent
occurrences of the same spin window at the same amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

abbrev Tag := ℕ × Finset Site × ℝ
abbrev Entry := Label ⊕ Tag
abbrev Sample := White.Sample × (Tag → Relay.Bit)

def old (D : Finset Label) : Finset Entry := D.image Sum.inl

def fresh (A : Finset Tag) : Finset Entry := A.image Sum.inr

def labels (D : Finset Label) (A : Finset Tag) := old D ∪ fresh A

@[simp] theorem mem_old {i : Label} {D : Finset Label} : Sum.inl i ∈ old D ↔ i ∈ D := by
  simp [old]

@[simp] theorem mem_fresh {j : Tag} {A : Finset Tag} : Sum.inr j ∈ fresh A ↔ j ∈ A := by
  simp [fresh]

@[simp] theorem old_left (D : Finset Label) : (old D).toLeft = D := by
  ext i
  simp

@[simp] theorem old_right (D : Finset Label) : (old D).toRight = ∅ := by
  ext i
  simp [old]

@[simp] theorem fresh_left (A : Finset Tag) : (fresh A).toLeft = ∅ := by
  ext i
  simp [fresh]

@[simp] theorem fresh_right (A : Finset Tag) : (fresh A).toRight = A := by
  ext i
  simp

@[simp] theorem labels_left (D : Finset Label) (A : Finset Tag) :
    (labels D A).toLeft = D := by
  ext i
  simp [labels,fresh]

@[simp] theorem labels_right (D : Finset Label) (A : Finset Tag) :
    (labels D A).toRight = A := by
  ext i
  simp [labels,old]

theorem labels_eq (F : Finset Entry) : labels F.toLeft F.toRight = F := by
  ext i
  cases i <;> simp [labels,old,fresh]

@[simp] theorem old_union (D E : Finset Label) : old (D ∪ E) = old D ∪ old E :=
  image_union _ _

@[simp] theorem fresh_union (A B : Finset Tag) : fresh (A ∪ B) = fresh A ∪ fresh B :=
  image_union _ _

theorem labels_union (D E : Finset Label) (A B : Finset Tag) :
    labels D A ∪ labels E B = labels (D ∪ E) (A ∪ B) := by
  simp only [labels,old_union,fresh_union]
  ac_rfl

@[simp] theorem old_fresh (D : Finset Label) (A : Finset Tag) :
    Disjoint (old D) (fresh A) := by
  simp [old,fresh,disjoint_left]

def same : Agreement Entry Sample
  | .inl i, x, y => White.same i x.1 y.1
  | .inr j, x, y => x.2 j = y.2 j

def On {E : Type*} (J : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (f : Sample → E) : Prop :=
  ∀ x y, (∀ i ∈ J, x.1.1 i = y.1.1 i) → (∀ j ∈ D, x.1.2 j = y.1.2 j) →
    (∀ j ∈ A, x.2 j = y.2 j) → f x = f y

theorem on_iff {J : Finset Site} {D : Finset White.Tag} {A : Finset Tag} {f : Sample → ℝ} :
    On J D A f ↔ Uses same (labels (White.labels J D) A) f := by
  constructor
  · intro h x y he
    exact h x y (fun i hi => he (.inl (.inl i)) (by simp [labels,White.labels,hi]))
      (fun j hj => he (.inl (.inr j)) (by simp [labels,White.labels,hj]))
      (fun j hj => he (.inr j) (by simp [labels,hj]))
  intro h x y hs hw hm
  apply h x y
  rintro ((i | j) | j) hi
  · exact hs i (by simpa [labels,White.labels,old,fresh] using hi)
  · exact hw j (by rcases j with ⟨i,v⟩; simpa [labels,White.labels,truth,old,fresh] using hi)
  · exact hm j (by simpa [labels,old,fresh] using hi)

def fair : Measure Relay.Bit := (4 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure fair where
  measure_univ := by
    rw [fair,smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card,
      show Fintype.card Relay.Bit = 4 by decide]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

theorem integral_fair (f : Relay.Bit → ℝ) : (∫ y, f y ∂fair) = (∑ y, f y) / 4 := by
  rw [fair,integral_smul_measure,integral_fintype .of_finite]
  simp [Measure.real,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]

abbrev bits : Measure (Tag → Relay.Bit) := Measure.infinitePi fun _ : Tag => fair

abbrev base := White.base.prod bits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
