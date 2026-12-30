module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Spectrum

/-! The ordinary neutral column reads the same cubic state in every
finite band, including those with levels above three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Meet.Reading Stress Finset
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Stress.Insertion.Radial (Eigen flow_symm UnitRadius band_mono)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s)

local notation "G" => magneticExtension (normalizedKernel Q)

theorem degree_orthogonal {x y : space Q Δ} {d : ℝ}
    (u : Radial.System Q Δ) (hx : Eigen G Δ 3 x) (hy : Eigen G Δ d y) (hd : d ≠ 3) :
    ⟪x,y⟫ = 0 := by
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have h := flow_symm u.geometry.conformal u.geometry.bounded ht x y
  rw [hx _ ht,hy _ ht,real_inner_smul_left,real_inner_smul_right] at h
  have hm : StrictAnti (fun a : ℝ => (1/2:ℝ)^a) :=
    fun _ _ ha => Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) ha
  exact (mul_eq_mul_right_iff.mp h).resolve_left (fun e => hd (hm.injective e).symm)

private theorem cubic_read (j : Fin r) {y : space Q Δ} (hy : Eigen G Δ 3 y) :
    Band.read v hy (p.ordinary w j) = ⟪s.vector j,y⟫ := by
  let U := Band.cut Q Δ 3
  let b := (Band.modeFrame v 3).basis
  let Y : U := ⟨y,hy.band⟩
  let c := b.repr Y
  have hp (x : space Q Δ) :
      ⟪x,y⟫ = ∑ i, c i * ⟪x,Band.modeVector v 3 i⟫ := by
    have he : ∑ i, c i • Band.modeVector v 3 i = y := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using!
        congrArg U.subtype (b.sum_repr Y)
    conv_lhs => rw [← he,_root_.inner_sum]
    exact sum_congr rfl fun _ _ => real_inner_smul_right _ _ _
  have hz (i : Band.ModeIndex Q Δ 3) (hi : Band.modeDegree v 3 i ≠ 3) : c i = 0 := by
    rw [show c i = ⟪b i,Y⟫ from b.repr_apply_apply Y i,real_inner_comm]
    exact degree_orthogonal v.system hy ((Band.modeFrame v 3).law i) hi
  let X := p.ordinary w j
  have hl (n : ℕ) : Band.read v hy (piece X n) =
      ∑ i, c i * Band.readings v 3 (piece X n) i := by
    obtain ⟨f,hf⟩ := v.representative _ (piece_local X n)
    rw [Band.read_cylinder v hy hf,hp,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Band.modeDegree v 3 i = 3
    · rw [Band.readings_local v 3 hf,hi,mul_left_comm]
    rw [hz i hi,zero_mul,zero_mul,mul_zero]
  have hX (i : Band.ModeIndex Q Δ 3) :
      Band.readings v 3 X i = ⟪s.vector j,Band.modeVector v 3 i⟫ := by
    rw [Band.readings_three he]
    exact p.ordinary_read w j i
  have hsum : HasSum (fun n => ∑ i, c i * Band.readings v 3 (piece X n) i)
      (∑ i, c i * Band.readings v 3 X i) :=
    hasSum_sum fun i _ => ((Band.read_controlled v ((Band.modeFrame v 3).law i)).read_sum X).mul_left _
  rw [hp]
  simp_rw [← hX]
  exact ((Band.read_controlled v hy).read_sum X).unique (hsum.congr_fun hl)

/-- A neutral ordinary observable has no additional high energy readings. -/
theorem cubic_coordinate (V : Band.Spectrum s T) (j : Fin r) (i : Band.ModeIndex Q Δ T) :
    Band.readings v T (p.ordinary w j) i = ⟪s.vector j,Band.modeVector v T i⟫ := by
  by_cases hi : Band.modeDegree v T i = 3
  · have h (d : ℝ) (h : Eigen G Δ d (Band.modeVector v T i)) (hd : d = 3) :
        Band.read v h (p.ordinary w j) = ⟪s.vector j,Band.modeVector v T i⟫ := by
      subst d
      exact cubic_read p w j h
    exact h _ ((Band.modeFrame v T).law i) hi
  rw [degree_orthogonal v.system (mem_eigen.mp (s.mode j).1) ((Band.modeFrame v T).law i) hi]
  have h := Band.readings_atEnergy (d := 3) v V.cutoff V.outside (p.ordinary w j) i
  rw [p.ordinary_fixed] at h
  have hw : (1:ℝ) < width m := one_lt_two.trans v.wide
  have hm : StrictMono (fun t : ℝ => (width m:ℝ)^t) :=
    fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt hw ht
  by_contra hn
  have he : (1:ℝ) * Band.readings v T (p.ordinary w j) i =
      (width m:ℝ)^(3-Band.modeDegree v T i) * Band.readings v T (p.ordinary w j) i :=
    (one_mul _).trans h
  exact hi (sub_eq_zero.mp (hm.injective ((Real.rpow_zero _).trans (mul_right_cancel₀ hn he)).symm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
