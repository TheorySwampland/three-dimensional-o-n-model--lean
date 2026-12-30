module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Region
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose

/-! The wall square determines a finite set of planar sites. At
every row where the entire control window fits, the core digits
and the rim digits give a partition of this square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Critical (Spacing)
open Thermal.Exclusion.Detection.Positive (prior square)
open Positive.Disk (Exterior attach)
open Positive.Disk.Split (Mask Column actual)
open Positive.Cross.Plane (State)
open Equator.Plane (Bit block block_mono mem_block layer place)
open Equator.Plane.Bridge (area Row Config)
open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Arm.Law (bits)
open Planar.Recovery.Plane.Arm.Product.Reset (reset reset_norm)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Hole.Project (entries Normalized)
open UniqueCFT.Entropy
open Angle (Within exchange flag)
open scoped Classical InnerProductSpace Topology Matrix.Norms.L2Operator

variable {h i : ℕ} {s : Finset Bit} {t : ℕ → ℝ} {a : ℕ → Spacing} {X Z : Set ℂ}

def window (h : ℕ) : Finset Sweep.Site :=
  Finset.univ.image (Scale.address (h := h))

theorem window_iff (v : Sweep.Site) : v ∈ window h ↔ exchange (place v) ∈ square h := by
  constructor
  · intro hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    rw [Scale.exchange_address]
    exact x.property
  intro hv
  exact Finset.mem_image.mpr ⟨⟨_,hv⟩,Finset.mem_univ _,Scale.address_place v hv⟩

theorem window_within (h k : ℕ) : Within h (block k (window h)) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact (window_iff _).mp (mem_block.mp hv).1

theorem window_covers (hs : Within h s) {k : ℕ} (hk : ∀ x ∈ s, x.2 < k) :
    s ⊆ block k (window h) := fun x hx => mem_block.mpr
  ⟨(window_iff _).mpr (hs _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)),hk x hx⟩

theorem point (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (i : ℕ) (v : Sweep.Site) :
    Plane.samplePoint t i v = planePosition (a i) v := by
  rw [Plane.samplePoint,Real.exp_neg,← he i,Equator.Contact.Outer.planePosition_eq]

def Fits (a : ℕ → Spacing) (D : Set ℂ) (i h : ℕ) : Prop :=
  ∀ v, planePosition (a i) v ∈ D → v ∈ window h

theorem bit_subset {D : Set ℂ} (hf : Fits a D i h) (q : ℕ × ℕ) :
    bits a D (i,q) ⊆ block q.2 (window h) := by
  intro k hk
  obtain ⟨hk,hv⟩ := (Planar.Recovery.Plane.Arm.Law.mem_bits _ _ _ _).mp hk
  exact mem_block.mpr ⟨hf _ hv,(mem_block.mp hk).2⟩

theorem partition (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hf : Fits a X i h) {q : ℕ × ℕ} (hq : window h ⊆ layer q.1) :
    Cell.Partition (Scale.shell t X i h) (bits a X (i,q)) (block q.2 (window h)) := by
  have hu := bit_subset hf q
  have hw := window_within h q.2
  have hx : Within h (bits a X (i,q)) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact hw _ (Finset.mem_image.mpr ⟨k,hu hk,rfl⟩)
  refine ⟨hw,⟨hx,?_⟩,hu,?_⟩
  · intro v hv
    obtain ⟨k,hk,hv⟩ := Finset.mem_image.mp hv
    have h₁ : (⟨_,hx _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩)⟩ : Positive.Rank.Patch h) = v :=
      Subtype.ext ((congrArg exchange hv).trans (Angle.twice _))
    rw [← h₁]
    apply Scale.shell_inside
    rw [point he]
    exact ((Planar.Recovery.Plane.Arm.Law.mem_bits _ _ _ _).mp hk).2
  intro j hj
  change Plane.samplePoint t i (Scale.address ⟨exchange (place j.val.1),_⟩) ∉ X
  rw [Scale.address_place,point he]
  exact fun h' => hj ((Planar.Recovery.Plane.Arm.Law.mem_bits _ _ _ _).mpr
    ⟨block_mono le_rfl hq j.property,h'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample
end
