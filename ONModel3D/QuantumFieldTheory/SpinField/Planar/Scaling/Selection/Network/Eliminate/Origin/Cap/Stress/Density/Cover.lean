module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Block
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Positivity

/-! Resolve all slots of one compact monomial with a common smooth
partition of unity on small balls. Each piece retains the original support
restriction and the same nonnegative partitions also act on envelopes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density

open Critical QFTInfra.Foundation Metric Set
open Stress.Multiple.Expansion.Window (Block)
open scoped Manifold ContDiff Classical

def width (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

structure Cover (k : ℕ) where
  center : Finset (Point 2)
  weight : ↥center → Point 2 → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  total : ∀ x, ∑ i, weight i x ≤ 1
  small : ∀ i, tsupport (weight i) ⊆ ball i.val (width k)

namespace Cover

variable {k : ℕ} (P : Cover k) {b : Block} {f g : RealTest}

def Fills (b : Block) : Prop :=
  ∀ j x, x ∈ tsupport ⇑(b.f j) → ∑ i, P.weight i x = 1

theorem exists_filling (hb : b.compact) (k : ℕ) : ∃ P : Cover k, P.Fills b := by
  let K := ⋃ i, tsupport ⇑(b.f i)
  have hK : IsCompact K := isCompact_iUnion hb
  have hw : 0 < width k := by unfold width; positivity
  obtain ⟨s,_,hs,hcover⟩ := hK.finite_cover_balls hw
  let U (i : ↥hs.toFinset) := ball i.val (width k)
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Point 2)
    hK.isClosed U (fun _ => isOpen_ball) fun x hx => by
      obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hcover hx)
      exact mem_iUnion.mpr ⟨⟨z,hs.mem_toFinset.mpr hz⟩,hx'⟩
  have ht (x) : ∑ i, p i x ≤ 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_le_one x
  refine ⟨⟨hs.toFinset,fun i => p i,fun i => (p i).contMDiff.contDiff,p.nonneg,ht,hp⟩,?_⟩
  intro j x hx
  exact p.sum_finsupport' x (mem_iUnion.mpr ⟨j,hx⟩) (Finset.subset_univ _)

def piece (i : ↥P.center) (f : RealTest) : RealTest :=
  if hf : HasCompactSupport ⇑f then
    (hf.mul_left (f := P.weight i)).toSchwartzMap ((P.smooth i).mul (f.smooth ⊤))
  else 0

theorem piece_apply (i : ↥P.center) (hf : HasCompactSupport ⇑f) (x : Point 2) :
    P.piece i f x = P.weight i x * f x := by
  rw [piece,dite_eq_left hf]
  rfl

theorem piece_compact (i : ↥P.center) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(P.piece i f) := by
  rw [piece,dite_eq_left hf]
  exact hf.mul_left (f := P.weight i)

theorem piece_support (i : ↥P.center) (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(P.piece i f) ⊆ tsupport ⇑f ∩ ball i.val (width k) := by
  rw [piece,dite_eq_left hf]
  exact fun _ hx => ⟨tsupport_mul_subset_right (f := P.weight i) (g := ⇑f) hx,
    P.small i (tsupport_mul_subset_left (f := P.weight i) (g := ⇑f) hx)⟩

theorem piece_le (i : ↥P.center) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (h : ∀ x, |f x| ≤ g x) (x : Point 2) :
    |P.piece i f x| ≤ P.piece i g x := by
  rw [P.piece_apply i hf,P.piece_apply i hg,abs_mul,abs_of_nonneg (P.nonneg i x)]
  exact mul_le_mul_of_nonneg_left (h x) (P.nonneg i x)

theorem piece_sum (hb : b.compact) (hp : P.Fills b) (j : Fin b.n) :
    ∑ i, P.piece i (b.f j) = b.f j := by
  apply SchwartzMap.ext
  intro x
  simp only [sum_apply,P.piece_apply _ (hb j),← Finset.sum_mul]
  by_cases hx : b.f j x = 0
  · rw [hx,mul_zero]
  rw [hp j x (subset_tsupport _ hx),one_mul]

end Cover
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density
end
