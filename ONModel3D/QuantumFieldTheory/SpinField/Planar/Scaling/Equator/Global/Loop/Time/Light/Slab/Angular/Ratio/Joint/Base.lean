module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Local

/-! # Local insertions on the two sides of a transfer step -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Classical Matrix.Norms.L2Operator

/-- A local reading of a transfer step that can be inserted by a contraction on
each side. The contractions may change records only at the support sites. -/
structure Mark (n : ℕ) (b d : ℕ+) where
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
    Flat.layer n b d u v * read u v = (X * Flat.layer n b d * Y) u v

namespace Mark

variable {n : ℕ} {b d : ℕ+}

private theorem one_off {u v : Flat.Layer n b d}
    (h : (1 : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) u v ≠ 0)
    (i : Flat.Section b d) : u i = v i := by
  have huv : u = v := by
    by_contra hne
    exact h (by simp [hne])
  exact congrFun huv i

/-- A periodic matrix acting before the transfer step. -/
def ofMatrix {s : Finset Bit} (q : Sweep.Site → Flat.Section b d)
    (hfit : ∀ j ∈ s, j.2 < n) (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M : Matrix (Row s) (Row s) ℂ) (hM : ‖M‖ ≤ 1) : Mark n b d where
  support := (s.image Prod.fst).image q
  read := Chess.ratio (Flat.layer n b d) (matrixPeriod q hfit M)
  X := matrixPeriod q hfit M
  Y := 1
  norm_X := (norm_matrixPeriod_le q hfit hq M).trans hM
  norm_Y := norm_one.le
  X_off h i hi := matrixPeriod_eq_off q hfit hq M h i hi
  Y_off h i _ := by exact one_off h i
  read_local hu hv := ratio_matrixPeriod_local q hfit M hu
    (fun i hi => hv i (subset_periodNeighbourhood _ hi))
  factor u v := by
    rw [mul_one]
    let z := (matrixPeriod q hfit M * Flat.layer n b d : Matrix _ _ ℂ) u v
    change Flat.layer n b d u v * (z / Flat.layer n b d u v) = z
    exact mul_div_cancel₀ z (layer_entry_ne_zero u v)

/-- The reading that leaves a transfer step unchanged. -/
def one (n : ℕ) (b d : ℕ+) : Mark n b d where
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

end Mark
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
