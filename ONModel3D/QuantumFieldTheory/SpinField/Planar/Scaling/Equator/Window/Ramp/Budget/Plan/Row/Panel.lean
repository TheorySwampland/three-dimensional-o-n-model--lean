module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Separated
import Mathlib.Tactic.Linarith

/-! Restrict the retained Gaussian table to one parent. Distinct
readings at the same site retain their individual labels, and the
remaining magnetic windows are supported outside the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale StatisticalMechanics
open Trial.Magnetic.Joint (Copies Separated)
open Trial.Magnetic.Joint.Copy (b index label_eq)
open Trial.Substitute (remain limited_subset)
open Bridge (Limited tags)

variable {ν : State} {R : ℕ} {N X Z U P : ℝ} {t : Grid ν R N}
    {W : Finset Site} (q : t.Visit W) {D : Finset White.Tag}

def inside (D : Finset White.Tag) := D.filter fun e => e.1 ∈ q.T

theorem separated (D : Finset White.Tag) : Separated q.T (inside q D) D q.interior q.A := by
  refine ⟨filter_subset _ _,filter_subset _ _,fun _ he => (mem_filter.mp he).2,
    fun _ hj => (mem_filter.mp hj).2,?_,?_⟩
  · intro e he hx
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hx⟩)
  intro j hj
  obtain ⟨ha,hne⟩ := mem_sdiff.mp hj
  have hs := q.outer_split ha (Subset.refl _)
  exact (subset_sdiff.mp (hs.resolve_left fun h => hne (mem_filter.mpr ⟨ha,h⟩))).2

theorem table (hx : 0 < X) (hl : Limited D Z) (c : Copies X (inside q D) 1) :
    Table (t.extent q.i) q.T (inside q D) X Z (b c) := by
  refine ⟨hx,limited_subset hl (filter_subset _ _),(separated q D).white_in,
    t.inset_card _ _,fun e => ?_⟩
  exact ⟨index c e.val,(label_eq c e).symm⟩

theorem retained {Y₀ Y : Panel} (hl : Limited (tags Y₀ ∪ tags Y) Z) :
    Limited (remain Y₀ Y q.cut) Z :=
  limited_subset hl (filter_subset _ _)

theorem white_room {Y₀ Y : Panel}
    (c : Copies X (inside q (remain Y₀ Y q.cut)) 1) {j : Trial.Magnetic.Tag}
    (hj : j ∈ c.labels) {x : Site} (hx : x ∈ j.2.1) :
    move x (box (t.reopen q.i)) ⊆ q.T \ q.Q := by
  obtain ⟨u,_,rfl⟩ := mem_map.mp hj
  rw [c.support] at hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp u.1.property
  rw [mem_singleton.mp hx]
  exact q.white_open h₂ (mem_filter.mp h₁).2

theorem count (p : t.Prepared U P) {o : Site} (hw : W ⊆ move o (box (2*R))) :
    ((insert q.trial q.interior).card:ℝ) ≤ N^4 := by
  have hh : q.interior.card ≤ (t.B W).card := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simpa only [Fintype.card_coe] using card_le_univ q.stopped
  have hb : ((t.B W).card:ℝ) ≤ 343 * N^2 := by
    have hd : N^t.δ ≤ N^2 := by
      rw [← Real.rpow_natCast,Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith [t.size.upper])
    exact (t.size.candidates hw).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  rw [card_insert_of_notMem (fresh q),Nat.cast_add,Nat.cast_one]
  have hn := p.large
  have hn' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 343) hn 2
  nlinarith only [(Nat.cast_le (α := ℝ)).mpr hh,hb,hn',
    mul_le_mul_of_nonneg_right hn' (sq_nonneg N)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end
