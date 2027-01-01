module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Words

/-! Realize the rectangular table of word readings in a fixed radial
Hilbert space. The translation of the exterior test tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow Filter Stress
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Spherical (Data Hall Smooth)
open Mobius (Inner Outer sphere)
open Mobius.Table (Clean Converges act state)
open Letter.Period.Magnetic.Short (lens)
open Slot (shrinkBy)
open Mark (Space moment)
open Stress.Insertion.Radial (UnitRadius)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {I O : Family} {B : Spacing}
    {L : Space ℝ →ₗ[ℝ] ℝ}

theorem shrink_inside (hi : Within I) {t : Spacing} (ht : UnitRadius t.val) :
    Within (shrinkBy t I) := by
  intro i
  change ((I.2 i).scale t).center ∈ Inner 0 1
  rw [Item.center_scale]
  have he := hi i
  refine ⟨smul_ne_zero ht.1.ne' he.1,?_⟩
  have hu := he.2
  rw [sub_zero] at hu
  rw [sub_zero,Geometry.radius_smul ht.1.le]
  exact (mul_le_of_le_one_left (Mobius.radius_nonneg _) ht.2).trans_lt hu

theorem separated (ho : Outside O) (hi : Within I)
    (hu : Mark.Interior O) (hv : Mark.Interior I) :
    Mark.Interior (join O I) := by
  refine ⟨hu.1.join hv.1,?_⟩
  have he : (fun i => ((join O I).2 i).center) =
      Fin.append (fun i => (O.2 i).center) (fun i => (I.2 i).center) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp only [Network.Flow.join,Fin.append_left]
    | right i => simp only [Network.Flow.join,Fin.append_right]
  rw [he]
  refine Fin.append_injective_iff.mpr ⟨hu.2,hv.2,fun i j h => ?_⟩
  exact (hi j).2.not_ge (le_of_lt (show (I.2 j).center ∈ Outer 0 1 from h ▸ ho i))

theorem remote_outside (q : Sphere) (hb : 1 < B.val) {k : ℕ}
    (h : Outside (place (0,(remote q B k 0).2) O)) :
    ∀ᶠ n in atTop, Outside (place (remote q B k n) O) := by
  have he : ∀ᶠ n in atTop, ∀ i : Fin O.1,
      (remote q B k n).1 + (remote q B k 0).2.val • (O.2 i).center ∈ Outer 0 1 := by
    refine eventually_all.mpr fun i => ?_
    have hi := (congrArg (fun x => x ∈ Outer 0 1)
      (place_center (0,(remote q B k 0).2) O i)).mp (h i)
    exact ((remote_limit q hb k).add_const _).eventually (open_outer.mem_nhds hi)
  filter_upwards [he] with n hn i
  exact (congrArg (fun x => x ∈ Outer 0 1)
    (place_center (remote q B k n) O i)).mpr (hn i)

theorem radial_read (s : Data Q K δ) (hL : Mark.Agrees L K δ) (hb : 1 < B.val)
    (ho : Outside O) (hi : Within I) (hu : Mark.Interior O) (hv : Mark.Interior I) (n : ℕ) :
    read (moment L) B I O n =
      ⟪Mobius.Table.state K δ (act δ (sphere 0 1 one_pos) (code δ O)),
        Stress.Insertion.Radial.flow (magneticExtension K) δ (lens B n).val
          (Mobius.Table.state K δ (code δ I))⟫ := by
  have ht : UnitRadius (lens B n).val := ⟨(lens B n).property,
    pow_le_one₀ (inv_nonneg.mpr B.property.le) (inv_le_one_of_one_le₀ hb.le)⟩
  have he := shrink_inside hi ht
  have hh : Mark.Interior (shrinkBy (lens B n) I) := by
    refine ⟨Mark.plain_scale _ hv.1,fun i j h => ?_⟩
    exact hv.2 (smul_right_injective _ ht.1.ne'
      (((Item.center_scale (lens B n) (I.2 i)).symm.trans h).trans (Item.center_scale _ (I.2 j))))
  rw [← Mobius.Table.state_stretch s.conformal s.bounded ht (clean _ hv hi),
    ← code_shrink,reflect s (clean _ hu ho) (clean _ hh he),read,
    value_word hL (separated ho he hu hh),Mark.word_join,map_mul]
  rfl

theorem placed (s : Data Q K δ) (hL : Mark.Agrees L K δ) (hs : Mark.Similar L)
    (hk : Smooth K) (hb : 1 < B.val) (hi : Mark.Interior I) :
    Placed K δ B (fun O : {w // Mark.Exterior w} => fun n i => read (moment L) B (column I i) O.val n) := by
  obtain ⟨q,hq⟩ := inside I
  refine ⟨fun i => Mobius.Table.state K δ (code δ (place q (column I i))),fun ⟨O,ho⟩ => ?_⟩
  obtain ⟨k,hk'⟩ := outside q hb ho
  obtain ⟨C,hC,h⟩ := bound s hk (outer_limit δ q hb ho hk')
  refine ⟨k,fun n => Mobius.Table.state K δ (act δ (sphere 0 1 one_pos)
    (code δ (place (remote q B k n) O))),C,hC,?_⟩
  filter_upwards [h,remote_outside q hb hk'] with n hn hu
  exact ⟨hn,fun i => (change hs q B k n (column I i) O).trans
    (radial_read s hL hb hu (hq i) (place_interior _ ⟨ho.1,ho.2.1⟩)
      (place_interior _ (interior_column hi i)) n)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
