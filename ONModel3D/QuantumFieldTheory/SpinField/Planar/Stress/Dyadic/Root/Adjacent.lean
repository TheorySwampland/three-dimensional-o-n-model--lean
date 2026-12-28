module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair

/-! Choose the physical cutoff once for two adjacent meshes. It is
twice the fine lattice length times its depth, so neither original
table is shortened. Its support constant is exactly 204. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

/-- Mesh geometry at the two consecutive readings. -/
structure Scheduled (N : Nets) (h : ℕ → ℝ) (A : ℝ) (n m : ℕ) : Prop where
  adjacent : Adjacent h n m
  coarse : N.length false = Mesh.length h n
  fine : N.length true = Mesh.length h m
  common : N.width = 2 * Mesh.length h m * Mesh.depth A (h m)

variable {h : ℕ → ℝ} {A : ℝ} {n m : ℕ} {N : Nets}

theorem Scheduled.comparable (hs : N.Scheduled h A n m) : N.Comparable := by
  intro b c
  cases b <;> cases c
  · linarith [N.length_pos false]
  · rw [hs.coarse,hs.fine]
    exact hs.adjacent.length_left
  · rw [hs.coarse,hs.fine]
    exact hs.adjacent.length_right
  · linarith [N.length_pos true]

theorem Scheduled.reach_eq (hs : N.Scheduled h A n m) :
    N.reach = reportRadius h 204 A m := by
  rw [reach,hs.common]
  change ⌈_⌉₊ = ⌈204 * Mesh.length h m * Mesh.depth A (h m)⌉₊
  congr 1
  ring

theorem Scheduled.one (hs : N.Scheduled h A n m) (hA : 0 ≤ A) :
    1 ≤ Mesh.depth A (h m) :=
  Mesh.depth_one hA hs.adjacent.fine (hs.adjacent.decrease.trans hs.adjacent.coarse)

theorem Scheduled.depth_lower (hs : N.Scheduled h A n m) (hA : 0 ≤ A) (b : Bool) :
    Mesh.depth A (h m) ≤ N.depth b := by
  rw [depth,le_div_iff₀ (N.length_pos b),hs.common,← hs.fine]
  exact (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (hs.comparable b true) (zero_le_one.trans (hs.one hA)))

theorem Scheduled.depth_upper (hs : N.Scheduled h A n m) (hA : 0 ≤ A) (b : Bool) :
    N.depth b ≤ 4 * Mesh.depth A (h m) := by
  rw [depth,div_le_iff₀ (N.length_pos b),hs.common,← hs.fine]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs.comparable true b) zero_le_two)
    (zero_le_one.trans (hs.one hA))).trans_eq ?_
  ring

theorem Scheduled.reach_le (hs : N.Scheduled h A n m) (hA : 0 ≤ A)
    {C : ℝ} (hC : 204 ≤ C) : N.reach ≤ reportRadius h C A m := by
  rw [hs.reach_eq]
  apply Nat.ceil_mono
  have hm : 0 ≤ Mesh.length h m := hs.fine ▸ (N.length_pos true).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hm)
    (zero_le_one.trans (hs.one hA))

theorem scheduled_exists (k : ℕ) (hk : 4 ≤ (k : ℝ)) (D : ℝ)
    (ha : Adjacent h n m) (hA : 0 ≤ A)
    (hn : 4*k ≤ Mesh.length h n) (hm : 4*k ≤ Mesh.length h m) :
    ∃ N : Nets, N.k = k ∧ N.D = D ∧ N.Scheduled h A n m := by
  let L (b : Bool) := if b then Mesh.length h m else Mesh.length h n
  have hc (b : Bool) : 4*(k:ℝ) ≤ L b := by cases b; exact hn; exact hm
  let M := Mesh.depth A (h m)
  have hM : 1 ≤ M := Mesh.depth_one hA ha.fine (ha.decrease.trans ha.coarse)
  have hp : 0 ≤ Mesh.length h m := by linarith
  have hcov (b : Bool) : L b ≤ 2 * Mesh.length h m * M := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hM)
    cases b
    · exact ha.length_left
    · exact le_mul_of_one_le_left hp one_le_two
  exact ⟨⟨k,hk,D,L,hc,_,hcov⟩,rfl,rfl,ha,rfl,rfl,rfl⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
