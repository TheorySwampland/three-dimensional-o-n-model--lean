module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Word.Draw

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average.Support

/-! Pull the whole upper table through the terminal channel. Its
lower support avoids the cylinder, so the private draws factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Hole

open Critical Reference MeasureTheory Meet Meet.Reading Finset
open Recovery.Layer.Band.Tree (extent width_extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Planar.Recovery.Strong.Magnetic (info)
open QFTInfra.Foundation (Point)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] {r : ℕ} (J : Channel (width r) A) {T : Finset Site}

def pull (g : (↥T → A) → ℝ) (y : ↥(J.support T) → A) : ℝ :=
  (J.block T y).mean g

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

theorem adjoint_table {q : Letters A} (hj : J.push q = q) (g : (↥T → A) → ℝ) (f : Hilbert q) :
    ⟪(Hilbert.tests q).expand T g,Orbit.step hj f⟫ =
      ⟪(Hilbert.tests q).expand (J.support T) (pull J g),f⟫ := by
  have hw (S : Finset Site) (x : ↥S → A) (F : Hilbert q) :
      ⟪(Hilbert.tests q).word S x,F⟫ = ∫ σ in event S x, F σ ∂q.toMeasure :=
    L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) _
  simp only [Tests.expand,sum_inner,real_inner_smul_left,hw]
  simp_rw [Meet.Terminal.column hj T _ f (Subset.rfl : J.support T ⊆ J.support T)]
  simp only [mul_sum,pull,UniqueCFT.Report.Law.mean]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hy : Reading.project (Subset.rfl : J.support T ⊆ J.support T) y = y := rfl
  rw [hy]
  ring

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

theorem support_clearance (v : Model Q Δ m A) (k : ℕ)
    {B : Channel (width (extent m k)) A} (hi : Mixing.Interior B)
    (hb : ∀ j ∈ B.cell, (width m:ℝ)^k/2 ≤ ‖j‖) :
    ∀ j ∈ B.support T, (width m:ℝ)^k/2 ≤ ‖j‖ := by
  intro j hj
  obtain ⟨i,_,ho⟩ := mem_biUnion.mp hj
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ho
  by_cases h : i = 0
  · simpa only [h,smul_zero,zero_add] using hb d hd
  refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans
    (width_clearance h (Meet.Terminal.cell hi ⟨d,hd⟩).property)
  rw [width_extent,Nat.cast_pow]
  exact pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans v.wide.le) (Nat.le_succ _)

theorem exterior_value (v : Model Q Δ m A) {L : ℝ} (hL : 16 ≤ L)
    (hT : ∀ j ∈ T, L/2 ≤ ‖j‖) (g : (↥T → A) → ℝ) :
    Measurable[info (Annulus.beyond 0 (L/4))] (Low.value v.W T g) ∧
      ∃ B : ℝ, ∀ ω, |Low.value v.W T g ω| ≤ B := by
  have hL' : 0 < L := (by norm_num : (0:ℝ) < 16).trans_le hL
  let R : Spacing := ⟨L/4,div_pos hL' (by norm_num)⟩
  have hm : Measurable[info {y : Point 2 | R.val < Critical.Interaction.radius y}]
      (Low.value v.W T g) := by
    let _ : MeasurableSpace (Field 2) := info {y : Point 2 | R.val < Critical.Interaction.radius y}
    refine measurable_sum _ fun x _ => measurable_const.mul ?_
    refine measurable_prod _ fun j _ => Low.exterior_letter v ?_ (x j)
    have h := hT j.val j.property
    have hj : ‖j.val‖ ≤ Critical.Interaction.radius (embed j.val) :=
      (embed_norm _).symm.le.trans (Collision.norm_le_radius _)
    have hR : R.val+2 ≤ ‖j.val‖ := by dsimp [R]; linarith only [hL,h]
    exact hR.trans hj
  refine ⟨hm.mono (Recovery.Strong.Magnetic.info_mono ?_) le_rfl,⟨∑ x, |g x|,?_⟩⟩
  · intro y hy
    change L/4 ≤ Critical.Interaction.radius (y-0)
    rw [sub_zero]
    exact (show L/4 < Critical.Interaction.radius y from hy).le
  · intro ω
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul,abs_of_nonneg (Image.weight_bounds v.W _ x ω).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (Image.weight_bounds v.W _ x ω).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Hole
end
