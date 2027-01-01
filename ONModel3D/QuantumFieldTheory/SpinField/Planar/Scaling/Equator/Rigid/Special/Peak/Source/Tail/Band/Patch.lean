module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Local
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Partition a signal into unit patches around any lattice center. The charge depends only on the number of occupied patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open scoped Topology
open StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap
open Strong.Local (index center count near inside)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}

namespace Band

def piece (z : Site) (s : ℕ) (b : Site → ℝ) (x y : Site) :=
  if index s (y-z) = x then b y else 0

variable {s n : ℕ} {a b : Site → ℝ}

theorem split (hs : 0 < s) (hb : ∀ y ∉ move z (box (n*s)), b y = 0)
    (D : Finset Site) (σ : SpinConfiguration 2) :
    ∑ x ∈ box n, Price.probe D (piece z s b x) σ = Price.probe D b σ := by
  unfold Price.probe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ move z (box (n*s))
  · have hy' : y-z ∈ box (n*s) := (mem_move z (y-z)).mp
      (by rwa [show z + (y-z) = y by abel])
    rw [← Finset.sum_mul]
    simp [piece,inside hs hy']
  simp [piece,hb y hy]


theorem price (h : Strong.Local.Uniform ν B C) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ y, a y ≤ B / Report.unit ν s) (h₂ : ∀ y, b y ≤ B / Report.unit ν s)
    (D : Finset Site) (z x : Site) :
    Price.mean D a (Price.envelope 1 (Price.probe D (piece z s b x))) ≤ C := by
  refine h hs (z+center s x) D ha (fun y => ?_) h₁ (fun y => ?_) (fun y hy => ?_)
  · exact ite_nonneg (hb y) le_rfl
  · unfold piece
    split
    · exact h₂ y
    exact (hb y).trans (h₂ y)
  refine ite_eq_right fun he => hy ?_
  have hn : y-z ∈ move (center s x) (box s) := by rw [← he]; exact near hs _
  let v := y-z-center s x
  have hv := (mem_move (center s x) v).mp (show center s x + v ∈ move (center s x) (box s)
    by rwa [show center s x + v = y-z by unfold v; abel])
  rw [← show z+center s x+v = y by unfold v; abel]
  exact (mem_move _ _).mpr hv

theorem cover (hR : 1 ≤ R) (ht : 0 ≤ F.t) (hρ : F.ρ ≤ 1)
    (hg : ∀ x, g x ≠ 0 → dist x (F.position z) ≤ 8*R) :
    F.CoversField g (move z (box (⌈3*(4*R)⌉₊ * ⌈exp F.t⌉₊))) := by
  intro x hx y hy
  rw [F.moved_iff,Nat.cast_mul]
  have he : exp (-F.t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hh := (dist_triangle (F.position y) x (F.position z)).trans (add_le_add hy (hg _ hx))
  exact mul_le_mul ((show dist (F.position y) (F.position z) ≤ 3*(4*R) by
    linarith only [hh,hρ,he,hR]).trans (Nat.le_ceil _)) (Nat.le_ceil _)
    (exp_pos _).le (Nat.cast_nonneg _)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
