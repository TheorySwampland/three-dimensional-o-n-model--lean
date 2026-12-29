module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetter

/-! Exterior conditionals detect a masked test on each fixed coarse value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open scoped RealInnerProductSpace

variable (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
open Letter.Reverse.Events (head tail)

theorem restricted_ext {f g : regular hk}
    (h : eliminate e i (flag {i} x f) = eliminate e i (flag {i} x g)) :
    flag {i} x f = flag {i} x g := by
  have he : condition q i (cut {i} x f.val) = condition q i (cut {i} x g.val) :=
    congrArg (fun u : regular hk => u.val) h
  have hu (S : Finset Site) (hi : i ∈ S) (y : ↥S → A) :
      ⟪(Hilbert.tests q).word S y,cut {i} x f.val⟫ =
        ⟪(Hilbert.tests q).word S y,cut {i} x g.val⟫ := by
    let p := singleton_subset_iff.mpr hi
    by_cases hx : project p y = x
    · obtain ⟨V,hv,rfl⟩ : ∃ V : Finset Site, i ∉ V ∧ S = insert i V :=
        ⟨S.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
      have ht : head i V y = x := hx
      have hw : cut {i} x ((Hilbert.tests q).word V (Letter.Reverse.Events.tail i V y)) =
          (Hilbert.tests q).word (insert i V) y := by
        rw [← cut_one,← cut_one,cut_commute,← insert_cut hv,← ht,adjoin_eq]
      have hs := congrArg (fun z => ⟪(Hilbert.tests q).word V (Letter.Reverse.Events.tail i V y),z⟫) he
      simp only [condition_inner hv,← cut_inner,hw] at hs
      rw [← cut_inner,← cut_inner,cut_word p,ite_eq_left hx]
      exact hs
    rw [← cut_inner,← cut_inner,cut_word p,ite_eq_right hx,inner_zero_left,inner_zero_left]
  obtain ⟨m,hm⟩ := cubes.cover {i}
  apply Subtype.ext
  refine tendsto_nhds_unique ((flag {i} x f).property.1.1.congr' ?_)
    (flag {i} x g).property.1.1
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Sample.localize_apply,Sample.localize_apply,Sample.projection,Sample.projection]
  apply congrArg ((Hilbert.tests q).expand _)
  funext y
  apply mul_left_cancel₀ ((source hk).positive _ y).ne'
  rw [← inner_average hk,← inner_average hk]
  exact hu _ (singleton_subset_iff.mp (hm.trans (cubes.increase hn))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
