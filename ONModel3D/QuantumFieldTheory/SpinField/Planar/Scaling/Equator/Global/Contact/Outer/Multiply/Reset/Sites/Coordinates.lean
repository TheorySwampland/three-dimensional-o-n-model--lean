module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Insertion.Reference
import Mathlib.Tactic.Tauto

/-! Five finite pattern registers, in the order used by the paired
amplitude and by the true joint-core conditional reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane (block)
open Plane.Bridge (Config)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {A B P Q R : Finset Sweep.Site}

abbrev SiteRow (A B P Q : Finset Sweep.Site) (k : ℕ) :=
  Entry.Head A P k × Entry.Head B Q k

abbrev SiteExterior (P Q R : Finset Sweep.Site) (k : ℕ) :=
  Pattern (block k R \ (block k P ∪ block k Q))

def siteTable (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (R : Finset Sweep.Site) (k : ℕ) :
    Matrix (SiteRow A B P Q k) (SiteExterior P Q R k) ℝ :=
  Label.Plane.array (Plane.data ν) (block k R) (Plane.block_mono le_rfl ha)
    (Plane.block_mono le_rfl hb) (Plane.block_disjoint k hd)

theorem block_union_subset (hR : P ∪ Q ⊆ R) (k : ℕ) :
    block k P ∪ block k Q ⊆ block k R := by
  rw [← Plane.block_union]
  exact Plane.block_mono le_rfl hR

def siteCoordinates (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ) :
    Pattern (block k R) ≃ SiteRow A B P Q k × SiteExterior P Q R k :=
  (Wave.pattern (Plane.block_disjoint k hd) (block_union_subset hR k)).trans
    ((Label.Plane.rings (Plane.block_mono le_rfl ha) (Plane.block_mono le_rfl hb)).prodCongr
      (Equiv.refl _))

abbrev SiteCore (A B : Finset Sweep.Site) (k : ℕ) := Pattern (block k A) × Pattern (block k B)

abbrev SiteRecord (A B P Q R : Finset Sweep.Site) (k : ℕ) :=
  (Entry.Rim A P k × Entry.Rim B Q k) × SiteExterior P Q R k

def jointCoordinates (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ) :
    Pattern (block k R) ≃ SiteCore A B k × SiteRecord A B P Q R k :=
  (siteCoordinates ha hb hd hR k).trans
    (((Equiv.prodProdProdComm _ _ _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem core_subset (ha : A ⊆ P) (hb : B ⊆ Q) (hR : P ∪ Q ⊆ R) : A ∪ B ⊆ R :=
  (Finset.union_subset_union ha hb).trans hR

def coreCoordinates (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (k : ℕ) :
    Pattern (block k (A ∪ B)) ≃ SiteCore A B k :=
  split (Plane.block_disjoint k (hd.mono ha hb)) (Plane.block_union k A B).symm

theorem record_union (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (hR : P ∪ Q ⊆ R) (k : ℕ) :
    (block k P \ block k A) ∪ (block k Q \ block k B) ∪
        (block k R \ (block k P ∪ block k Q)) =
      block k R \ block k (A ∪ B) := by
  rw [Plane.block_union k A B]
  ext b
  have ha' : b ∈ block k A → b ∈ block k P := fun h => Plane.block_mono (le_refl k) ha h
  have hb' : b ∈ block k B → b ∈ block k Q := fun h => Plane.block_mono (le_refl k) hb h
  have hd' : b ∈ block k P → b ∈ block k Q → False :=
    fun hp hq => Finset.disjoint_left.mp (Plane.block_disjoint k hd) hp hq
  have hp' : b ∈ block k P → b ∈ block k R :=
    fun h => block_union_subset hR k (Finset.mem_union_left _ h)
  have hq' : b ∈ block k Q → b ∈ block k R :=
    fun h => block_union_subset hR k (Finset.mem_union_right _ h)
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

def recordCoordinates (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (hR : P ∪ Q ⊆ R) (k : ℕ) :
    Pattern (block k R \ block k (A ∪ B)) ≃ SiteRecord A B P Q R k :=
  let h1 := Finset.sdiff_subset.trans (Finset.subset_union_left :
    block k P ⊆ block k P ∪ block k Q)
  let h2 := Finset.sdiff_subset.trans (Finset.subset_union_right :
    block k Q ⊆ block k P ∪ block k Q)
  (split (disjoint_sdiff_self_right.mono_left (Finset.union_subset h1 h2))
    (record_union ha hb hd hR k)).trans
      ((split ((Plane.block_disjoint k hd).mono Finset.sdiff_subset Finset.sdiff_subset) rfl).prodCongr
        (Equiv.refl _))

theorem jointCoordinates_split (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (hR : P ∪ Q ⊆ R) (k : ℕ) :
    jointCoordinates ha hb hd hR k =
      (Mutual.subsetSplit (Plane.block_mono (le_refl k) (core_subset ha hb hR))).trans
        ((coreCoordinates ha hb hd k).prodCongr (recordCoordinates ha hb hd hR k)) :=
  Equiv.ext fun _ => rfl

theorem siteTable_weight (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ) (w : SiteRow A B P Q k)
    (z : SiteExterior P Q R k) :
    siteTable ν ha hb hd R k w z =
      UniqueCFT.Entropy.weight (Plane.data ν) ((siteCoordinates ha hb hd hR k).symm (w,z)) :=
  Label.Plane.array_weight (Plane.data ν) _ _ _ _ (block_union_subset hR k) w z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
