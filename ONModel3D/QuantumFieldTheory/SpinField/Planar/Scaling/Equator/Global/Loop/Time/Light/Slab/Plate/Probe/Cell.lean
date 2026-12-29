module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Cell

/-! # The restriction of a placed probe to one chessboard cell -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open UniqueCFT.Entropy
open Chess (Box Local period firstCell cell)
open Recovery.Plane.Sheet.Mirror.Assembly (kernel)

namespace Pose

/-- The placed site, when it lies in the first cell, has the same coordinates
whether addressed through the cell or reduced modulo the full section. -/
theorem reduce_cell (q : Pose) (m k l : ℕ) [NeZero m] (z : Sweep.Site)
    (hz : 0 ≤ q.atSite z 0 ∧ q.atSite z 0 ≤ k ∧ 0 ≤ q.atSite z 1 ∧ q.atSite z 1 ≤ l) :
    (cell m (k+1) (0, Angular.cellIndex k (q.atSite z 0)),
      cell m (l+1) (0, Angular.cellIndex l (q.atSite z 1))) =
      q.reduce (period m k) (period m l) z := by
  have h := Angular.sectionAt_cell_coords m k l 0 (q.atSite z) (by simpa using hz)
  have hzero : Angular.sectionAt (0 : Flat.Section (period m k) (period m l)) 0 = 0 := by
    unfold Angular.sectionAt
    rw [add_zero]
    exact Prod.ext Int.cast_zero Int.cast_zero
  rw [hzero] at h
  simpa only [Pi.zero_apply, add_zero, reduce] using h

/-- A placed region fitting into one cell embeds into any periodic tiling
of that cell. -/
theorem reduce_cell_inj (q : Pose) (m k l : ℕ) [NeZero m] {A : Finset Sweep.Site}
    (h : ∀ z ∈ A, 0 ≤ q.atSite z 0 ∧ q.atSite z 0 ≤ k ∧ 0 ≤ q.atSite z 1 ∧ q.atSite z 1 ≤ l) :
    Set.InjOn (q.reduce (period m k) (period m l)) ↑A := by
  intro z hz w hw he
  have hz' := h z hz
  have hw' := h w hw
  rw [← q.reduce_cell m k l z hz', ← q.reduce_cell m k l w hw'] at he
  have h₀ := congrArg (fun p : ZMod m × Fin (k+1) => p.2.val)
    ((cell m (k+1)).injective (congrArg Prod.fst he))
  have h₁ := congrArg (fun p : ZMod m × Fin (l+1) => p.2.val)
    ((cell m (l+1)).injective (congrArg Prod.snd he))
  simp only [Angular.cellIndex_val hz'.2.1, Angular.cellIndex_val hw'.2.1] at h₀
  simp only [Angular.cellIndex_val hz'.2.2.2, Angular.cellIndex_val hw'.2.2.2] at h₁
  apply q.atSite_injective
  funext j
  fin_cases j
  · change q.atSite z 0 = q.atSite w 0
    omega
  · change q.atSite z 1 = q.atSite w 1
    omega

end Pose

namespace Probe

variable {n : ℕ}

/-- Read the two layers of a cell at the placed probe coordinates. -/
def cellRead (P : Probe n) (q : Pose) (k l : ℕ) : Local (Angular.Bits n) k l :=
  fun u v => P.read
    (fun z => u (Angular.cellIndex k (q.atSite z 0)) (Angular.cellIndex l (q.atSite z 1)))
    (fun z => v (Angular.cellIndex k (q.atSite z 0)) (Angular.cellIndex l (q.atSite z 1)))

/-- The cell reading gives the same marked transfer value in each periodic tiling. -/
theorem mark_cellRead (P : Probe n) (q : Pose) (m k l : ℕ) [NeZero m]
    (h : ∀ z ∈ P.region, 0 ≤ q.atSite z 0 ∧ q.atSite z 0 ≤ k ∧ 0 ≤ q.atSite z 1 ∧ q.atSite z 1 ≤ l)
    (rev : Bool) (u v : Flat.Layer n (period m k) (period m l)) :
    (P.mark q (period m k) (period m l) (q.reduce_cell_inj m k l h) rev).read u v =
      if rev then P.cellRead q k l (firstCell m k l v) (firstCell m k l u)
      else P.cellRead q k l (firstCell m k l u) (firstCell m k l v) := by
  rw [mark_read]
  have hread (x y : Flat.Layer n (period m k) (period m l)) :
      P.read (x ∘ q.reduce (period m k) (period m l)) (y ∘ q.reduce (period m k) (period m l)) =
        P.cellRead q k l (firstCell m k l x) (firstCell m k l y) := by
    unfold cellRead
    apply P.read_congr
    · intro z hz
      exact congrArg x (q.reduce_cell m k l z (h z hz)).symm
    · intro z hz
      exact congrArg y (q.reduce_cell m k l z (h z (P.sites_subset_region hz))).symm
  split <;> exact hread _ _

/-- With translation alone, the placed reading is the ordinary angular cell
reading with the probe's optional scalar conjugation. -/
theorem cellRead_translate (P : Probe n) (q : Pose) (k l : ℕ) (a : Sweep.Site)
    (hq : ∀ z, q.atSite z = z+a) (u v : Box (Angular.Bits n) k l) :
    P.cellRead q k l u v =
      if P.bar then star (Angular.cellRead k l n a P.M u v) else Angular.cellRead k l n a P.M u v := by
  let x (z : Sweep.Site) := u (Angular.cellIndex k (q.atSite z 0)) (Angular.cellIndex l (q.atSite z 1))
  let y (z : Sweep.Site) := v (Angular.cellIndex k (q.atSite z 0)) (Angular.cellIndex l (q.atSite z 1))
  have h : kernel P.M (layers x y) = kernel P.M (Angular.cellField a u v) := by
    apply Angular.kernel_local P.M
    · intro z _
      rw [layers_zero, Angular.cellField_zero]
      simp [x, hq z]
    · intro z _
      rw [layers_one, Angular.cellField_one]
      simp [y, hq z]
  change (if P.bar then star (kernel P.M (layers x y)) else kernel P.M (layers x y)) = _
  rw [h]
  rfl

end Probe
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
