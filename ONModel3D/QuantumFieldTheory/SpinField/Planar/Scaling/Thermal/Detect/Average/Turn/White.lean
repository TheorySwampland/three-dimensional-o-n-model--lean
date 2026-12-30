module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withheld
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution

/-! If a Gaussian site in the parent survives the omission, its
reopening box lies entirely inside the parent and avoids the two
true screens, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Budget.Geometry
open NonGaussian.Encounter (cube mem_cube)

variable {x y z : Site} {d k : ℕ}

private theorem touch_face (hx : x ∈ NonGaussian.Encounter.cube (corner d z) d)
    (i : Fin 3) (a : ℤ) (ha : a = corner d z i ∨ a = corner d z i + d - 1)
    (hd : |x i - a| ≤ (k:ℤ)) :
    x ∈ halo (border d 1 z) k := by
  let u := Function.update x i a
  refine mem_halo.mpr ⟨u,mem_sdiff.mpr ⟨NonGaussian.Encounter.mem_cube.mpr ?_,?_⟩,?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      simp only [u,Function.update_self]
      have := NonGaussian.Encounter.mem_cube.mp hx i
      omega
    simp only [u,Function.update_of_ne he]
    exact NonGaussian.Encounter.mem_cube.mp hx j
  · intro h
    have h₁ := NonGaussian.Encounter.mem_cube.mp h i
    simp only [u,Function.update_self] at h₁
    omega
  rw [dist_pi_le_iff (Nat.cast_nonneg _)]
  intro j
  by_cases he : j = i
  · subst j
    rw [Int.dist_eq]
    simp only [u,Function.update_self]
    exact_mod_cast hd
  simp only [u,Function.update_of_ne he,dist_self,Nat.cast_nonneg]

private theorem inset_open (hx : x ∈ inner d 1 z)
    (h : x ∉ halo (border d 1 z) k) (hy : y ∈ move x (box k)) :
    y ∈ inner d 1 z := by
  have hc := inner_subset d 1 z hx
  refine NonGaussian.Encounter.mem_cube.mpr fun i => ?_
  have hd := (dist_pi_le_iff (Nat.cast_nonneg _)).mp (Bridge.in_cube.mp hy) i
  rw [Int.dist_eq] at hd
  have he := abs_le.mp (show |y i - x i| ≤ (k:ℤ) by exact_mod_cast hd)
  have hh := NonGaussian.Encounter.mem_cube.mp hx i
  by_contra hn
  have ha : |x i - corner d z i| ≤ (k:ℤ) ∨
      |x i - (corner d z i + d - 1)| ≤ (k:ℤ) := by
    rw [abs_le,abs_le]
    omega
  rcases ha with ha|ha
  · exact h (touch_face hc i _ (Or.inl rfl) ha)
  exact h (touch_face hc i _ (Or.inr rfl) ha)

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Scale

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U : Finset Site} (q : t.Visit U)

theorem white_open (hx : x ∈ q.T) (hc : x ∉ q.cut) :
    move x (box (t.reopen q.i)) ⊆ q.T \ q.Q := by
  intro y hy
  have h : x ∉ halo q.Z (t.reopen q.i) :=
    fun hx => hc (halo_mono (subset_union_right (s₁ := q.Q))
      (show t.reopen q.i ≤ 16 * t.reopen q.i by omega) hx)
  refine mem_sdiff.mpr ⟨inset_open hx h hy,fun hz => hc ?_⟩
  exact mem_halo.mpr ⟨y,mem_union_left _ hz,((dist_comm x y).trans_le
    (Bridge.in_cube.mp hy)).trans (Nat.cast_le.mpr (by omega))⟩

end Visit

end

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)
open Trial.Magnetic (localH labels)
open Trial.Substitute (Comparison Generated remain)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Trial.Magnetic.Tag}

def sources (J P : Finset Site) :=
  P ∪ (J ∪ q.L) ∪ q.F ∪ q.A.biUnion fun j => j.2.1

structure Withheld (W : Finset Site) (μ : State) (X : ℝ)
    (V J P : Finset Site) (Y₀ Y : Panel) (B : ℝ) : Prop where
  comparison : Trial.Substitute.Comparison (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P))
    (Trial.Magnetic.labels (White.labels (J ∪ q.L) (Trial.Substitute.remain Y₀ Y q.cut)) q.A) (Trial.Magnetic.old (truth q.F))
    (Trial.Magnetic.fresh {q.trial}) (Trial.Magnetic.old (truth q.Z)) (t.continuation q.i) (B/N^9)
  generated : Trial.Substitute.Generated (q.sources J P) (Trial.Substitute.remain Y₀ Y q.cut)
    (Trial.Magnetic.old (truth P) ∪ (Trial.Magnetic.labels (White.labels (J ∪ q.L) (Trial.Substitute.remain Y₀ Y q.cut)) q.A ∪ Trial.Magnetic.old (truth q.F)))
  inside : q.sources J P ⊆ V
  room : ∀ x ∈ q.cut, move x (box (t.reopen q.i + 1)) ⊆ W
  clear : ∀ x ∈ q.cut, Disjoint (q.sources J P) (move x (box (t.reopen q.i + 1)))
  previous : J ∪ q.L ⊆ J ∪ W
  current : q.F ⊆ W
  magnetic : ∀ j ∈ q.A, j.2.1 ⊆ W
  removed : q.cut ⊆ W

theorem positive : 0 ≤ t.continuation q.i := (keep_pos t.size.base ..).le

theorem unit : t.continuation q.i ≤ 1 := by
  have h := t.resolution.level t.stop q.active
  exact (h.profile.keep_lt_one h.large h.start h.finish).le

theorem Withheld.free {q : t.Visit U} {W V J P : Finset Site} {μ : State} {X B : ℝ}
    {Y₀ Y : Panel} (h : q.Withheld W μ X V J P Y₀ Y B) :
    ∀ x ∈ q.cut, Disjoint (q.sources J P) (move x (box (t.reopen q.i))) :=
  fun x hx => (h.clear x hx).mono_right (fun _ hy => Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hy).trans (Nat.cast_le.mpr (Nat.le_succ _))))

end Visit

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
