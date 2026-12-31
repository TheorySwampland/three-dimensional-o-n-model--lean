module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Invert
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Passage

/-! Invert a mixed product by testing the remaining openings
against an arbitrary word on the common exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Reference
open Letter.Packet.Field.Low (Setup)
open Selection.Return.Local
open Response (outsideBoth outside_punctured invert_within Openings withWord
  UniformMoment represents_product outside_restrict kelvin_exchange join_within outside_invert)
open Critical MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Plane.Vertex (offPole Punctured invertObservation within_good good_within)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen fixedEigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Insertion.Radial (Eigen Lowest)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within regionSpace raw_mem)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {P : Fin q → Smooth.Label s}

local notation "u" => v.system
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "obs" => raw v.system.regular.products

variable (h : Vertex.Joint Q)
    {x : Fin q → Point 2} {R : Spacing} {z : Fin q → space Q Δ}

private theorem inversion_slot (i : Fin q) (hz : Scalar (P i) (z i)) (hx : x i ≠ 0) {a : Block} (ha : Within (outsideBoth x R {i}) a) :
    ⟪insertion u h (P i).energy (z i) (inversion (x i)) R,obs (a.invert Δ)⟫ =
      radius (x i)^(2*(P i).energy) * ⟪insertion u h (P i).energy (z i) (x i) R,obs a⟫ := by
  have h₁ : Within (remote (x i) R) a := ha.mono fun _ hy => (hy.2 i (mem_singleton_self _)).1
  have h₂ : Within (remote (inversion (x i)) R) (Vertex.image Δ 0 a) := by
    rw [Vertex.image_zero_eq]
    exact invert_within outside_punctured (fun _ hy => (hy.2 i (mem_singleton_self _)).2) ha
  have hh := inversion_word h hz hx (within_good (ha.mono outside_punctured))
    h₁ h₂
  rwa [Vertex.image_zero_eq] at hh

private theorem inversion_test (hz : ∀ i, Scalar (P i) (z i))
    (hx : ∀ i, x i ≠ 0) (hR : Openings x R) (hI : Openings (inversion ∘ x) R)
    (J : Finset (Fin q)) (a : Block) (ha : Within (outsideBoth x R J) a) :
    withWord (fun i => insertion u h (P i).energy (z i) (inversion (x i)) R) J (a.invert Δ) =
      (∏ i ∈ J, radius (x i)^(2*(P i).energy)) * withWord (fun i => insertion u h (P i).energy (z i) (x i) R) J a := by
  let F i := insertion u h (P i).energy (z i) (x i) R
  let H i := insertion u h (P i).energy (z i) (inversion (x i)) R
  change withWord H J (a.invert Δ) = _ * withWord F J a
  induction J using Finset.induction_on generalizing a with
  | empty =>
    simp only [withWord,prod_empty,one_mul]
    exact (Block.invert_law v.system.normalized (within_good (ha.mono outside_punctured))).mixedMoment_eq.symm
  | @insert i J hi ih =>
    have hm (y : Fin q → Point 2) (j : Fin q) :
        UniformMoment Q (fun _ => ⇑(insertion u h (P j).energy (z j) (y j) R)) :=
      uniform_insertion u h (hz j).eigen (hz j).low (hz j).nonneg (fun _ => y j)
        (R := R) (r := fun _ => R) (fun _ => le_rfl)
    obtain ⟨X,hP⟩ := represents_product u F J a (hm x)
    obtain ⟨W,hW⟩ := represents_product u H J (a.invert Δ) (hm (inversion ∘ x))
    have hp : AEStronglyMeasurable[info (outsideBoth x R {i})] X μ := by
      refine hP.record (ha.mono (outside_restrict (singleton_subset_iff.mpr (mem_insert_self ..)))) ?_
      intro j hj
      have hji : j ∉ ({i} : Finset (Fin q)) := by
        rw [mem_singleton]
        exact fun e => hi (e ▸ hj)
      exact ((chamber_mem u (x j) R _).mp (insertion_inside u h (P j).energy (z j) _ _)).mono
        (info_mono (hR.subset hji))
    have hh : AEStronglyMeasurable[info (chamber (inversion (x i)) R)] (H i) μ :=
      (chamber_mem u _ _ _).mp (insertion_inside u h (P i).energy (z i) _ _)
    have hv : chamber (inversion (x i)) R ⊆ offPole :=
      (hI.subset hi).trans outside_punctured
    rw [hP.insert hi,hW.insert hi,prod_insert hi]
    refine kelvin_exchange u outside_punctured hv hp hh
      (fun _ => inversion_slot h i (hz i) (hx i)) fun b hb => ?_
    have hbi : Within (outsideBoth x R J) (b.invert Δ) :=
      invert_within hv (fun _ hy => outside_invert (hI.subset hi hy)) hb
    have hc := ih _ (join_within (ha.mono (outside_restrict (subset_insert ..))) hbi)
    have he : (a.join (b.invert Δ)).invert Δ = (a.invert Δ).join b := by
      rw [Block.invert,Block.map_join]
      exact congrArg ((a.invert Δ).join ·) (Block.invert_twice (within_good (hb.mono hv)) Δ)
    rw [he,hW.join u,hP.join u] at hc
    exact hc

theorem inversion_moment (hz : ∀ i, Scalar (P i) (z i))
    (hx : ∀ i, x i ≠ 0) (hR : Openings x R) (hI : Openings (inversion ∘ x) R) :
    moment u h (fun i => (P i).energy) z (inversion ∘ x) R =
      (∏ i, radius (x i)^(2*(P i).energy)) * moment u h (fun i => (P i).energy) z x R := by
  let a := Shear.Net.Window.empty
  have h₁ (ω : Field 2) : a.value ω = 1 := by
    change (∏ i : Fin 0, ω (a.tests i)) = 1
    exact Fintype.prod_empty _
  have h₂ (ω : Field 2) : (a.invert Δ).value ω = 1 := by
    change (∏ i : Fin 0, ω ((a.invert Δ).tests i)) = 1
    exact Fintype.prod_empty _
  have he := inversion_test h hz hx hR hI univ a (fun i => Fin.elim0 i)
  simp only [withWord,h₁,h₂,mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
