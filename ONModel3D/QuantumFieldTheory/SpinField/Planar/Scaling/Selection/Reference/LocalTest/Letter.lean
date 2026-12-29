module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cancellation

/-! The finite weighted posterior updates measured exterior words by the original private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series MvPowerSeries
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk} (w : Density ι e)
    {S U V : Finset Site}

theorem stage_inner (e : Estimates hk) (hs : S ⊆ U) (x : ↥S → A) (f : regular hk) :
    ⟪(Hilbert.tests q).word S x,(finite_step e U f).val⟫ =
      ⟪(Hilbert.tests q).word S x,(reverse e f).val⟫ := by
  let Q := source hk
  change ⟪(Hilbert.tests q).word S x,Reverse.stage Q K q U f.val⟫ =
      ⟪(Hilbert.tests q).word S x,step hk f.val⟫
  have he := Q.average_residual S (step hk f.val) x
  rw [map_sub,← Q.localize_apply] at he
  rw [← Reverse.project Q hk,inner_average hk,inner_average hk,
    ← sub_eq_zero,← mul_sub,← map_sub]
  have hu := Q.average_residual S (Q.localize U (step hk f.val)) x
  rw [map_sub,← Q.localize_apply,Q.localize_small hs] at hu
  rw [map_sub]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr ((sub_eq_zero.mp hu).trans (sub_eq_zero.mp he).symm))

variable [Fintype ι]

theorem Density.weighted_report (hs : S ⊆ U) (x : ↥S → A)
    (z : Series ι (regular hk)) (d : ι →₀ ℕ) :
    (w.image U).report S x (operate (w.posterior U) z) d =
      ⟪(Hilbert.tests q).word S x,(reverse e (Series.term d (w.reading z))).val⟫ := by
  rw [report,normal,term_linear]
  exact stage_inner e hs x _

theorem Density.weighted_flag {i : Site} (hi : i ∉ S) (hs : insert i S ⊆ U)
    (x : ↥S → A) (y : ↥({i} : Finset Site) → A) (z : Series ι (regular hk)) (d : ι →₀ ℕ) :
    (w.image U).report S x
      (linear ((label (hk := hk)).mark {i} y) (operate (w.posterior U) z)) d =
      (w.image (U.erase i)).report S x (operate (w.posterior (U.erase i))
        (linear ((label (hk := hk)).pull K {i} y) z)) d := by
  have hre : Commute w.operator (C ((label (hk := hk)).pull K {i} y)) := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_mul_C,coeff_C_mul]
    exact LinearMap.ext fun f => times_pull _ _ (w.entry d) f
  have hm := (w.image U).outside y
  have hm' : Commute (w.image U).operator (C ((label (hk := hk)).mark {i} y)) := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_mul_C,coeff_C_mul]
    exact hm d
  have hs' : S ⊆ U.erase i := subset_erase.mpr ⟨(subset_insert _ _).trans hs,hi⟩
  rw [report,← operate_C,← operate_mul,hm'.eq,operate_mul,operate_C,normal,
    term_linear,term_linear,w.weighted_report hs',reading,← operate_C,← operate_mul,hre.eq,
    operate_mul,operate_C,term_linear]
  change ⟪(Hilbert.tests q).word S x,cut {i} y (finite_step e U _).val⟫ = _
  rw [← cut_inner,cut_insert hi,stage_inner e hs,← cut_insert hi,cut_inner]
  exact (condition_inner hi x _).symm.trans ((congrArg
    (fun z : regular hk => ⟪(Hilbert.tests q).word S x,z.val⟫)
      (eliminate_insert e i y _)).trans (condition_inner hi x _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
