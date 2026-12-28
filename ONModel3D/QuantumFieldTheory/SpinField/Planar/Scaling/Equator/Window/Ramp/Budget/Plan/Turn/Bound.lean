module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Known

/-! At every intermediate level both the new white panel and all
current records are private readings of the same fixed region.
This pays for a failed geometric test by the original true-site price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open NonGaussian (betaChi)
open Trial.Magnetic (Entry Inside old fresh localH)
open Budget.Geometry (location)

variable {ν μ : State} {R : ℕ} {N X : ℝ} (t : Grid ν R N) {V W P : Finset Site}
    {E : Finset Entry} {D : Finset Label} {Y : Panel}

theorem private_bound (hμ : ResamplesWindow betaChi V μ) (hp : Disjoint P W)
    (hy : Y.support ⊆ W) (he : Inside W E) :
    cmi (localH μ X V) (old (truth P)) (old (D ∪ Y.read)) E ∈
      Set.Icc 0 (cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  have hs := Trial.Magnetic.submodular hμ X
  have hd : Disjoint (old (truth P)) E := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact disjoint_left.mp hp hx (he _ hk (mem_singleton_self _))
  have hi : Inside W (old Y.read) :=
    Trial.Magnetic.inside_old.mpr (by rwa [sites_read])
  refine ⟨hs.cmi_nonneg_of_disjoint hd,?_⟩
  rw [Trial.Magnetic.old_union,← Trial.Magnetic.local_cmi_old]
  apply process hs (Trial.Magnetic.old_disjoint (truth_disjoint hp))
    (Trial.Magnetic.old_disjoint (truth_read ..))
  apply Trial.Magnetic.private_channels hμ
  intro i hi' x hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (mem_union_right _
    (Trial.Magnetic.mem_old.mpr ((mem_truth _ _).mpr (hi.union he i hi' hx)))))

variable {J S : Finset Site} {c : Site} (g : Gap c R S)

theorem wall_subset {i : ℕ} (hw : 1/g.width ≤ N^t.β)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) (hi : i ≤ t.f) :
    t.wall (location t.r ω b) i ⊆ t.W g J := by
  cases i with
  | zero =>
    intro y hy
    have hh := (Nat.le_mul_of_pos_right t.r t.size.side_pos).trans t.size.block_fits
    exact Geometry.support t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
      t.size.block_fits ω b (Bridge.in_cube.mpr
        ((Bridge.in_cube.mp hy).trans (Nat.cast_le.mpr hh)))
  | succ i =>
    rw [wall]
    exact sdiff_subset.trans (t.covers_parent g hw hi ω b)

theorem response_inside {i : ℕ} (hw : 1/g.width ≤ N^t.β)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) (hi : i ≤ t.f) (j : t.StopIndex) :
    Inside (t.W g J) (t.response ω b i j) := by
  rw [response]
  split
  · rename_i hx
    refine Trial.Magnetic.inside_fresh.mpr ?_
    intro q hq
    rw [mem_singleton.mp hq]
    exact t.covers_all g hw (hx.trans_le hi) ω b
  exact Trial.Magnetic.inside_truth.mpr (t.wall_subset g hw ω b hi)

theorem stage_inside {i : ℕ} (hw : 1/g.width ≤ N^t.β)
    (ω : t.Ω (t.U g J)) (hi : i ≤ t.f) (z : t.Stops (t.U g J)) :
    Inside (t.W g J) (t.stage ω i ∅ z) := by
  intro a ha
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
  rw [ite_eq_right (notMem_empty _)] at hb
  exact t.response_inside g hw ω b hi (z b) a hb

theorem bounded (hμ : ResamplesWindow betaChi V μ)
    (hw : 1/g.width ≤ N^t.β) (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (ω : t.Ω (t.U g J)) (i : ℕ) (hi : i ≤ t.f) (z : t.Stops (t.U g J)) :
    t.value ω (localH μ X V) (old (truth P)) (old (D ∪ Y.read)) i z ∈
      Set.Icc 0 (cmi (Shell.H μ X V) (truth P) D (truth (t.W g J))) :=
  private_bound hμ hp hy (t.stage_inside g hw ω hi z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
