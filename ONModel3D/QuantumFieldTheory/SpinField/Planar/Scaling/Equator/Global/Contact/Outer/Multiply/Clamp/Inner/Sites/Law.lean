module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Exterior
import Mathlib.Tactic.Tauto

/-! The nested true digit law has the four core and exterior registers
needed by the inner coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Sites

open Filter MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block)
open Plane.Bridge (Config)
open Entry (Head Rim head rim)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {A C B D : Finset Sweep.Site}

def outside (C B D : Finset Sweep.Site) (k : ℕ) (σ : Config) : Rim C B k × Rim B D k :=
  (rim C B k σ,rim B D k σ)

theorem measurable_outside (C B D : Finset Sweep.Site) (k : ℕ) : Measurable (outside C B D k) :=
  (Entry.measurable_rim _ _ _).prodMk (Entry.measurable_rim _ _ _)

def table (ν : ProbabilityMeasure Config) (A C B D : Finset Sweep.Site) (k : ℕ) :
    Inner.Table (Pattern (block k A)) (Rim A C k) (Rim C B k) (Rim B D k) :=
  Clamp.joint ν.toMeasure (head A C k) (outside C B D k)

theorem table_nonneg (ν : ProbabilityMeasure Config) (k : ℕ) (w : Head A C k)
    (s : Rim C B k × Rim B D k) : 0 ≤ table ν A C B D k w s := measureReal_nonneg

theorem table_total (ν : ProbabilityMeasure Config) (A C B D : Finset Sweep.Site) (k : ℕ) :
    ∑ s, ∑ w, table ν A C B D k w s = 1 := by
  rw [Finset.sum_comm]
  exact Clamp.total_joint ν (Entry.measurable_head _ _ _) (measurable_outside _ _ _ _)

theorem rim_union (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ) :
    (block k B \ block k C) ∪ (block k D \ block k B) = block k D \ block k C := by
  ext w
  have hC : w ∈ block k C → w ∈ block k B := fun h => Plane.block_mono le_rfl hCB h
  have hB : w ∈ block k B → w ∈ block k D := fun h => Plane.block_mono le_rfl hBD h
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

def rimCoordinates (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ) : Rim C D k ≃ Rim C B k × Rim B D k :=
  split (disjoint_sdiff_self_right.mono_left Finset.sdiff_subset) (rim_union hCB hBD k)

def exteriorCoordinates (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ) :
    Rim A D k ≃ Rim A C k × (Rim C B k × Rim B D k) :=
  (rimCoordinates hAC (hCB.trans hBD) k).trans
    ((Equiv.refl _).prodCongr (rimCoordinates hCB hBD k))

theorem exteriorCoordinates_read (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ) (σ : Config) :
    exteriorCoordinates hAC hCB hBD k (rim A D k σ) = (rim A C k σ,outside C B D k σ) := rfl

def exteriorWord (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ)
    (u : Rim A C k) (y : Rim C B k) (z : Rim B D k) : Rim A D k :=
  (exteriorCoordinates hAC hCB hBD k).symm (u,y,z)

theorem exteriorWord_read (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ) (σ : Config) :
    exteriorWord hAC hCB hBD k (rim A C k σ) (rim C B k σ) (rim B D k σ) = rim A D k σ :=
  (Equiv.symm_apply_eq _).mpr (exteriorCoordinates_read hAC hCB hBD k σ).symm

def coreCoordinates (hAC : A ⊆ C) (hCB : C ⊆ B) (k : ℕ) :
    Pattern (block k B) ≃ Head A C k × Rim C B k :=
  (Mutual.subsetSplit (Plane.block_mono (le_refl k) hCB)).trans
    ((Mutual.subsetSplit (Plane.block_mono (le_refl k) hAC)).prodCongr (Equiv.refl _))

def signal (hAC : A ⊆ C) (hCB : C ⊆ B) (k : ℕ) {I : Type} [DecidableEq I]
    (b : Head B D k → I) (i : I) : Inner.Signal (Pattern (block k A)) (Rim A C k) (Rim C B k) (Rim B D k) :=
  fun w s => (Redraw.flag i (b ((coreCoordinates hAC hCB k).symm (w,s.1),s.2)) : ℂ)

theorem signal_read (hAC : A ⊆ C) (hCB : C ⊆ B) (k : ℕ) {I : Type} [DecidableEq I]
    (b : Head B D k → I) (i : I) (σ : Config) :
    signal hAC hCB k b i (head A C k σ) (outside C B D k σ) =
      (Redraw.flag i (b (head B D k σ)) : ℂ) := by
  let e := coreCoordinates hAC hCB k
  change (Redraw.flag i (b (e.symm (e (Entry.observe (block k B) σ)),rim B D k σ)) : ℂ) = _
  rw [e.symm_apply_apply]
  rfl

theorem norm_signal_le (hAC : A ⊆ C) (hCB : C ⊆ B) (k : ℕ) {I : Type} [DecidableEq I]
    (b : Head B D k → I) (i : I) (w : Head A C k) (s : Rim C B k × Rim B D k) :
    ‖signal hAC hCB k b i w s‖ ≤ 1 := by
  unfold signal Redraw.flag
  split_ifs <;> simp

theorem tv_eq_exterior (ν : ProbabilityMeasure Config) (hCB : C ⊆ B) (hBD : B ⊆ D) (k : ℕ)
    {I : Type} [DecidableEq I] (a : Head A C k → I) :
    tvLeft (table ν A C B D k) a = Entry.left ν.toMeasure
      (head A C k) (Entry.observe (block k D \ block k C)) (Label.tag a) := by
  rw [← Clamp.left_reindex ν.toMeasure _ (g := Entry.observe (block k D \ block k C))
    (h := outside C B D k) (Label.tag a) (rimCoordinates hCB hBD k) (fun _ => rfl)]
  rw [Entry.left_joint _ (measurable_outside C B D k) _
    (p := fun w => table ν A C B D k w.1 w.2) (fun _ _ => rfl),Fintype.sum_prod_type_right]
  unfold tvLeft
  rfl

theorem tv_price {ν : ProbabilityMeasure Config} {A C B D : Rows.Sites} {k : ℕ → ℕ}
    (hCB : ∀ i, C i ⊆ B i) (hBD : ∀ i, B i ⊆ D i)
    {I : Type} [DecidableEq I] {a : ∀ i, Head (A i) (C i) (k i) → I} {η : ℝ}
    (h : Rows.Price (k := k) ν a η) :
    ∀ᶠ i in atTop, tvLeft (table ν (A i) (C i) (B i) (D i) (k i)) (a i) ≤ η := by
  filter_upwards [h.exterior] with i hi
  rw [tv_eq_exterior ν (hCB i) (hBD i) (k i)]
  exact hi _ disjoint_sdiff_self_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Sites
end
