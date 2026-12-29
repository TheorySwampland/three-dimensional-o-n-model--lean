module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular

/-! Keep the all-moment core invariant under masks, conditional deletion and prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

variable (e : Estimates hk)

def eliminate (i : Site) : Module.End ℝ (regular hk) :=
  (condition q i).toLinearMap.restrict fun f hf => regular_condition e i ⟨f,hf⟩

def reverse : Module.End ℝ (regular hk) :=
  (step hk).toLinearMap.restrict fun f hf => regular_step e ⟨f,hf⟩

def flag (S : Finset Site) (x : ↥S → A) : Module.End ℝ (regular hk) :=
  (restrict q S x).toLinearMap.restrict fun f hf => regular_cut S x ⟨f,hf⟩

theorem eliminate_idem (i : Site) (f : regular hk) :
    eliminate e i (eliminate e i f) = eliminate e i f :=
  Subtype.ext (condition_twice _ _)

theorem eliminate_flag {i : Site} {S : Finset Site} (hi : i ∉ S)
    (x : ↥S → A) (f : regular hk) :
    eliminate e i (flag (hk := hk) S x f) = flag S x (eliminate e i f) :=
  Subtype.ext (condition_cut hi x _)

def label : Action.Mask A (regular hk) where
  mark := flag
  total S f := Subtype.ext (by
    rw [Submodule.coe_sum]
    exact partition S f.val)
  nested h x y f := by
    apply Subtype.ext
    change cut _ _ (cut _ _ _) = _
    rw [nested h]
    split <;> rfl

theorem label_one (S : Finset Site) (x : ↥S → A) :
    (label (hk := hk)).mark S x ⟨_,regular_one e⟩ = ⟨_,regular_word e S x⟩ :=
  Subtype.ext (cut_one S x)

theorem read_label (S : Finset Site) (x : ↥S → A) (f : regular hk) :
    ((label (hk := hk)).pull K S x f).val = (indicator q).pull K S x f.val := by
  simp only [Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rfl

theorem eliminate_insert (i : Site) (x : ↥({i} : Finset Site) → A) (f : regular hk) :
    eliminate e i ((label (hk := hk)).mark {i} x (reverse e f)) =
      eliminate e i (reverse e ((label (hk := hk)).pull K {i} x f)) := by
  apply Subtype.ext
  change condition q i (cut _ _ (step hk f.val)) = condition q i
    (step hk ((label (hk := hk)).pull K {i} x f).val)
  rw [read_label,insertion hk]

theorem eliminate_parent (hc : Mixing.Interior K) (i : Site) (f : regular hk) :
    eliminate e (parent K i) (reverse e (eliminate e i f)) =
      eliminate e (parent K i) (reverse e f) :=
  Subtype.ext (erase_parent hk hc i _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
