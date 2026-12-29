module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action

/-! A bounded real digit table acts on the vacuum by the corresponding
bounded cylinder reading of each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Matrix UniqueCFT.Entropy Loop.Time.Light
open Recovery.Plane.Hole (Reading)
open Plane (Bit block)
open scoped Matrix.Norms.L2Operator Kronecker

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (A : Sites) (k : ℕ → ℕ) (f : ∀ i, Pattern (block (k i) (A i)) → ℝ)
  (hb : ∀ i w, |f i w| ≤ 1)

def readingAt (i : ℕ) : Reading :=
  ⟨block (k i) (A i),f i,hb i⟩

def diagonalTable : Table (low A k) where
  matrix p := diagonal (fun w => (f p.1 w : ℂ))
  bounded := ⟨1,fun p => by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hb p.1 w⟩

private theorem onRegion_diagonal' {s D : Finset Bit} (h : s ⊆ D) (g : Pattern s → ℂ) :
    Wave.onRegion h (diagonal g) =
      toEuclideanCLM (𝕜 := ℂ) (n := Pattern D) (diagonal (g ∘ Wave.restrictBits h)) := by
  let e := split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)
  change toEuclideanCLM (𝕜 := ℂ) (n := Pattern D)
    ((diagonal g ⊗ₖ (1 : Matrix (Pattern (D \ s)) (Pattern (D \ s)) ℂ)).submatrix e e) = _
  rw [← diagonal_one,diagonal_kronecker_diagonal,submatrix_diagonal_equiv]
  simp only [mul_one]
  rfl

theorem diagonalTable_family :
    (diagonalTable A k f hb).family = Reading.multiplier (readingAt A k f hb) := by
  apply Subtype.ext
  funext p
  by_cases hp : block (k p.1) (A p.1) ⊆ Patch.total p
  · change (diagonalTable A k f hb).family.val p =
      Reading.rowMultiplier (readingAt A k f hb) p
    rw [(diagonalTable A k f hb).family_apply hp,diagonalTable,onRegion_diagonal']
    unfold Reading.rowMultiplier
    apply congrArg (fun g : Pattern (Patch.total p) → ℂ =>
      toEuclideanCLM (𝕜 := ℂ) (n := Pattern (Patch.total p)) (diagonal g))
    funext w
    change (f p.1 (Wave.restrictBits hp w) : ℂ) =
      (((readingAt A k f hb p.1).wave p w : ℝ) : ℂ)
    have hs : (readingAt A k f hb p.1).s ⊆ Patch.total p := hp
    rw [Reading.wave,dite_eq_left hs]
    rfl
  · change Edge.Coarse.act (low A k p) _ p = Reading.rowMultiplier (readingAt A k f hb) p
    rw [Edge.Coarse.act,dite_eq_right hp,Reading.rowMultiplier]
    have he : (fun w => ((readingAt A k f hb p.1).wave p w : ℂ)) = 0 := by
      funext w
      have hs : ¬(readingAt A k f hb p.1).s ⊆ Patch.total p := hp
      rw [Reading.wave,dite_eq_right hs]
      rfl
    rw [he]
    change 0 = toEuclideanCLM (𝕜 := ℂ) (n := Pattern (Patch.total p)) (diagonal fun _ => 0)
    rw [diagonal_zero,map_zero]

theorem diagonalTable_wave (V : Ultrafilter Index) :
    (diagonalTable A k f hb).read V (Ultra.vector V Wave.state) =
      Ultra.vector V (Reading.waveSeq (readingAt A k f hb)) := by
  rw [Table.read,diagonalTable_family]
  exact Reading.multiplier_state _ V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
