module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average

/-! An invariant physical mode sees the same inner product before
and after rotating a finite letter table. Thus averaging at the
letter level preserves the entire selected coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Letter.Packet.Field (Model)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixedEigen mem_eigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Joining.Lifting (Frame)
open Joining.Lifting.Lattice (base)
open Carrier.Balance (FixedOn)
open Carrier.Spin.Signal (Observes)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n N a : ℕ} {v : Model Q Δ m A} {d C : ℝ} {G : Reference.Source}
    {E : Submodule ℝ (space Q Δ)} {V : Hilbert v.q}

open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Letter.Packet.Field.Annulus.Symmetry (action)
open Joining.Lifting.Lattice (operator_eq)
open Stress.Shear.Positive (vacuum)

variable [FiniteDimensional ℝ E] (hg : Reference.Generates G (normalizedLaw Q))
    (h : Sector E 3) (e : E ≃ₗ[ℝ] F) (hf : E ≤ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed v.system v.orthogonal)

include hf in
theorem undo_rotate (hB : 1 < B) (a : Group3) (w : space Q Δ) :
    h.undo (physical v) hB (Selection.Letter.Packet.Field.Annulus.Symmetry.action v.system v.orthogonal a w) =
      h.undo (physical v) hB w := by
  have hu : Selection.Letter.Packet.Field.Annulus.Symmetry.action v.system v.orthogonal a w - w ∈ Eᗮ := by
    refine (E.mem_orthogonal' _).mpr fun y hy => ?_
    have ha := (Selection.Letter.Packet.Field.Annulus.Symmetry.action v.system v.orthogonal a).inner_map_map w y
    rw [show Selection.Letter.Packet.Field.Annulus.Symmetry.action v.system v.orthogonal a y = y from hf hy a] at ha
    rw [inner_sub_left,ha,sub_self]
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((h.undo_zero (physical v) hB _).mpr hu))

include hf in
theorem rotated_table (g : Word A n → ℝ) (a : Group3) :
    read (actual v) (physical v) hg h e n
      (((base v).symmetric.action (base v).respects).operator a
        ((Hilbert.tests v.q).expand (box n) g)) =
      table (actual v) (physical v) hg h e n g := by
  rw [← operator_eq,Meet.Restart.Layer.Cubic.operator_expand,table_apply,read_apply,read_apply,
    actual_column,actual_column,word_expand,word_expand,
    Selection.Letter.Packet.Field.Low.rotated (v := v),undo_rotate (v := v) h hf]

include hf in
theorem average_table (g : Word A n → ℝ) :
    table (actual v) (physical v) hg h e n (symmetrize (base v) n g) =
      table (actual v) (physical v) hg h e n g := by
  have hc : (Fintype.card Group3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [table_apply,symmetrize_expand,Spectrum.Base.project,(base v).symmetric.project,map_smul,map_sum]
  simp_rw [rotated_table hg h e hf]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
