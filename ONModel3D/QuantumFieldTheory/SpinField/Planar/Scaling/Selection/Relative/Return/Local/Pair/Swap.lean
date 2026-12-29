module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Translate

/-! Translation invariance reverses the displacement on interchange of
the labels. This symmetry is exact before taking any quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap average)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d) (w : Level s he e)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v d) (EnergyIndex v e) B

local notation "τ" => residue a.drift M a.experiment.zero

open Meet.Restart.Layer (shiftMap_add shiftMap_zero)

local notation "S" => shiftMap v.fixed v.homogeneous
local notation "F" => Series (Fin r) (regular v.fixed)

theorem shift_blend (u : Site) (x y : F) :
    linear (S u) (blend x y) = blend (linear (S u) x) (linear (S u) y) := by
  apply Series.ext
  intro c
  simp only [term_linear,blend_term,map_sum,Letter.Period.shift_times]

theorem shift_cancel (u : Site) (x : F) :
    linear (S u) (linear (S (-u)) x) = x := by
  apply Series.ext
  intro c
  rw [term_linear,term_linear,← LinearMap.comp_apply,← shiftMap_add,add_neg_cancel,
    shiftMap_zero,one_apply_eq_self]

theorem raw_swap (u : Site) (x y : F) :
    raw s (-u) x y = raw s u y x := by
  rw [raw_apply,raw_apply,← reading_translate s u,shift_blend,shift_cancel,blend_comm]

theorem matrix_swap (u : Site) : matrix z w a M (-u) = (matrix w z a M u)ᵀ := by
  ext i j
  simp only [matrix,Matrix.transpose_apply,Matrix.of_apply,raw_swap]

theorem normalize_swap (Y : Matrix (EnergyIndex v e) (EnergyIndex v d) B) :
    normalize z w a M Yᵀ = (normalize w z a M Y)ᵀ := by
  rw [normalize_apply,normalize_apply,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,add_comm d]

theorem power_swap (n : ℕ) (Y : Matrix (EnergyIndex v e) (EnergyIndex v d) B) :
    (normalize z w a M ^ n) Yᵀ = ((normalize w z a M ^ n) Y)ᵀ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ' (normalize w z a M),mul_apply_eq_comp,mul_apply_eq_comp,ih,
      normalize_swap]

theorem depth_swap (u : Site) (n : ℕ) :
    atDepth z w a M (-u) n = (atDepth w z a M u n)ᵀ := by
  rw [atDepth,atDepth,smul_neg,matrix_swap,power_swap]

theorem kernel_swap {u : Site} (hu : u ≠ 0) :
    kernel z w a M (-u) = (kernel w z a M u)ᵀ := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  apply tendsto_nhds_unique (coordinate z w a M (neg_ne_zero.mpr hu) L)
  let T := Matrix.transposeLinearEquiv (EnergyIndex v e) (EnergyIndex v d) ℝ B
  apply (coordinate w z a M hu (L.comp T.toLinearMap)).congr
  intro n
  rw [depth_swap]
  rfl

theorem gram_swap {z₃ : Level s he 3} (p : Projection z₃) (W : Letter.Period.Neutral s)
    {u : Site} (hu : u ≠ 0) :
    gram p a M W (-u) = (gram p a M W u)ᵀ := by
  rw [gram,gram,pull_apply,pull_apply,kernel_swap _ _ _ _ hu,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
