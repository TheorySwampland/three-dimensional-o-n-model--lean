module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Control

/-! Let the ambient table grow with the excised set held fixed.
Its signed density becomes measurable off that set in quadratic
mean. The finite deletion price disappears in this limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

private theorem best (v : Letter.Packet.Field.Model Q Δ m A) (S : Finset Site)
    (x y : Hilbert v.q) :
    ‖x - (source v.fixed).localize S x‖ ≤ ‖x-y‖ + ‖y - (source v.fixed).localize S y‖ := by
  refine le_trans (b := ‖x - (source v.fixed).localize S y‖) ?_
    (norm_sub_le_norm_sub_add_norm_sub ..)
  rw [Sample.localize_apply,Sample.localize_apply]
  exact (source v.fixed).best _ _ _

theorem omit_sites (hL : L ∈ space v.fixed) (hC : Letter.Packet.Controlled L)
    (W : Finset Site) (hW : ∀ i ∈ W, ∀ x, L (eliminate v.estimates i x) = L x) :
    Tendsto (fun n => ‖(V (box n)).val - (V (box n \ W)).val‖) atTop (𝓝 0) := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W hi ih =>
    let x := fun n => (V (box n)).val
    let y := fun n => condition v.q i (x n)
    let S := fun n => box n \ W
    obtain ⟨κ,hκ,h⟩ := v.K.positive
    have hq : Lower v.q κ := v.fixed ▸ v.K.lower v.q hκ.le h
    have ht := one_condition hL hC i (hW i (mem_insert_self ..))
    have hu := ih fun j hj => hW j (mem_insert_of_mem hj)
    have hv := ht.add ((ht.add hu).const_mul (Real.sqrt κ)⁻¹)
    simp only [add_zero,mul_zero] at hv
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hv
    rw [sdiff_insert,← restriction v.estimates L _ ((erase_subset ..).trans sdiff_subset)]
    refine (best v _ (x n) (y n)).trans (add_le_add le_rfl ?_)
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hκ)]
    refine (Meet.Restart.Layer.erase_bound v.fixed hκ.le hq
      (condition_twice i (x n)) (S n)).trans ?_
    rw [norm_sub_rev (x n) (y n),← restriction v.estimates L _ (show box n \ W ⊆ box n from sdiff_subset)]
    exact best v _ (y n) (x n)

open Reference.Action.Series

theorem interior_limit {r : ℕ} (s : Letter.Packet.Field.Low.Setup v r)
    (D : ℕ) (d : Fin r →₀ ℕ) :
    let F := table v.estimates (term d (law s D))
    Tendsto (fun n => ‖(F (box n)).val - (F (box n \ box (D/2))).val‖) atTop (𝓝 0) :=
  omit_sites (price s D d) (controlled s D d) _ (fun _ h => invariant s h d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
