module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Joint.Base
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Joint.Symmetry

/-! # Local insertions on the two sides of a transfer step -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Angular hiding Mark
open Light.Slab.Angular.Mark (one_off norm_transpose norm_map_conj transpose_eq)
open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Classical Matrix.Norms.L2Operator

/-- A local reading of a transfer step that can be inserted by a contraction on
each side. The contractions may change records only at the support sites. -/
structure Mark (β : Length.Band) (n : ℕ) (b d : ℕ+) where
  support : Finset (Flat.Section b d)
  read : Flat.Layer n b d → Flat.Layer n b d → ℂ
  X : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ
  Y : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ
  norm_X : ‖X‖ ≤ 1
  norm_Y : ‖Y‖ ≤ 1
  X_off {u v : Flat.Layer n b d} :
    X u v ≠ 0 → ∀ i ∉ support, u i = v i
  Y_off {u v : Flat.Layer n b d} :
    Y u v ≠ 0 → ∀ i ∉ support, u i = v i
  read_local {u u' v v' : Flat.Layer n b d} :
    (∀ i ∈ periodNeighbourhood support, u i = u' i) →
    (∀ i ∈ periodNeighbourhood support, v i = v' i) → read u v = read u' v'
  factor (u v : Flat.Layer n b d) :
    Strip.Flat.layer β n b d u v * read u v = (X * Strip.Flat.layer β n b d * Y) u v

namespace Mark

variable {β : Length.Band} {n : ℕ} {b d : ℕ+}

/-- A periodic matrix acting before the transfer step. -/
def ofMatrix (β : Length.Band) {s : Finset Bit} (q : Sweep.Site → Flat.Section b d)
    (hfit : ∀ j ∈ s, j.2 < n) (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M : Matrix (Row s) (Row s) ℂ) (hM : ‖M‖ ≤ 1) : Mark β n b d where
  support := (s.image Prod.fst).image q
  read := Chess.ratio (Strip.Flat.layer β n b d) (matrixPeriod q hfit M)
  X := matrixPeriod q hfit M
  Y := 1
  norm_X := (norm_matrixPeriod_le q hfit hq M).trans hM
  norm_Y := norm_one.le
  X_off h i hi := matrixPeriod_eq_off q hfit hq M h i hi
  Y_off h i _ := by exact one_off h i
  read_local hu hv := Strip.Angular.ratio_matrixPeriod_local β q hfit M hu
    (fun i hi => hv i (subset_periodNeighbourhood _ hi))
  factor u v := by
    rw [mul_one]
    let z := (matrixPeriod q hfit M * Strip.Flat.layer β n b d : Matrix _ _ ℂ) u v
    change Strip.Flat.layer β n b d u v * (z / Strip.Flat.layer β n b d u v) = z
    exact mul_div_cancel₀ z (Strip.Cycle.layer_ne_zero β n b d u v)

/-- The reading that leaves a transfer step unchanged. -/
def one (β : Length.Band) (n : ℕ) (b d : ℕ+) : Mark β n b d where
  support := ∅
  read := fun _ _ => 1
  X := 1
  Y := 1
  norm_X := norm_one.le
  norm_Y := norm_one.le
  X_off h i _ := by exact one_off h i
  Y_off h i _ := by exact one_off h i
  read_local _ _ := rfl
  factor _ _ := by rw [one_mul, mul_one, mul_one]

open scoped ComplexConjugate ComplexOrder

private theorem layer_map_conj : (Strip.Flat.layer β n b d).map conj = Strip.Flat.layer β n b d := by
  ext u v
  simp [Strip.Flat.layer, Kernel.complexTransfer]

private theorem layer_transpose : (Strip.Flat.layer β n b d)ᵀ = Strip.Flat.layer β n b d := by
  rw [transpose_eq, layer_map_conj]
  exact (Strip.Flat.layer_pos β n b d).isHermitian.eq

/-- Reverse the order of the two layers in a reading. -/
def reverse (M : Mark β n b d) : Mark β n b d where
  support := M.support
  read := fun u v => M.read v u
  X := M.Yᵀ
  Y := M.Xᵀ
  norm_X := by rw [Light.Slab.Angular.Mark.norm_transpose]; exact M.norm_Y
  norm_Y := by rw [Light.Slab.Angular.Mark.norm_transpose]; exact M.norm_X
  X_off h i hi := (M.Y_off h i hi).symm
  Y_off h i hi := (M.X_off h i hi).symm
  read_local hu hv := M.read_local hv hu
  factor u v := by
    have h : Strip.Flat.layer β n b d u v = Strip.Flat.layer β n b d v u :=
      (congrArg (fun Z : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ => Z u v)
        (layer_transpose (β := β) (n := n) (b := b) (d := d))).symm
    have ht : (M.X * Strip.Flat.layer β n b d * M.Y : Matrix _ _ ℂ)ᵀ =
        M.Yᵀ * Strip.Flat.layer β n b d * M.Xᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, layer_transpose, Matrix.mul_assoc]
    calc
      _ = Strip.Flat.layer β n b d v u * M.read v u := by rw [h]
      _ = (M.X * Strip.Flat.layer β n b d * M.Y : Matrix _ _ ℂ)ᵀ u v := M.factor v u
      _ = _ := by rw [ht]

/-- Conjugate all values of a reading. -/
def «conj» (M : Mark β n b d) : Mark β n b d where
  support := M.support
  read := fun u v => (starRingEnd ℂ) (M.read u v)
  X := M.X.map (starRingEnd ℂ)
  Y := M.Y.map (starRingEnd ℂ)
  norm_X := by rw [norm_map_conj]; exact M.norm_X
  norm_Y := by rw [norm_map_conj]; exact M.norm_Y
  X_off h i hi := M.X_off (fun hz => h (by simp [Matrix.map_apply, hz])) i hi
  Y_off h i hi := M.Y_off (fun hz => h (by simp [Matrix.map_apply, hz])) i hi
  read_local hu hv := congrArg (starRingEnd ℂ) (M.read_local hu hv)
  factor u v := by
    have hk : (starRingEnd ℂ) (Strip.Flat.layer β n b d u v) = Strip.Flat.layer β n b d u v :=
      congrArg (fun Z : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ => Z u v)
        (layer_map_conj (β := β) (n := n) (b := b) (d := d))
    have hc := congrArg (starRingEnd ℂ) (M.factor u v)
    rw [map_mul, hk] at hc
    have hm : (M.X * Strip.Flat.layer β n b d * M.Y : Matrix _ _ ℂ).map (starRingEnd ℂ) =
        M.X.map (starRingEnd ℂ) * Strip.Flat.layer β n b d * M.Y.map (starRingEnd ℂ) := by
      rw [Matrix.map_mul, Matrix.map_mul, layer_map_conj]
    exact hc.trans (congrArg
      (fun Z : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ => Z u v) hm)

end Mark
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular
end
