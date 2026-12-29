module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.LetterLaw

/-! Transfer the single-letter root equations to all finite-moment tests and recover the erased posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Estimates hk} {w : ℕ → Density ι e}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}
    {a b : ι → MvPowerSeries ι ℝ}

theorem Predicts.insert_letter (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    {u : Density ι e} (hl : LetterLaw b u i U)
    (x : ↥({i} : Finset Site) → A) (f : regular hk) :
    lift (u.gamma i) (linear (flag {i} x) (backward b T (Series.embed f))) =
      backward b U (Series.embed ((label (hk := hk)).pull K {i} x f)) := by
  rw [h.masked k ha hb hab hba,u.blend_outer _ _ (k.exterior b _),
    h.corrected k ha hb hab hba hl,blend_unit _ e]

theorem Predicts.recover (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    {u : Density ι e} (hl : LetterLaw b u i U) (f : regular hk) :
    lift (u.gamma i) (backward b T (Series.embed f)) = backward b U (Series.embed f) := by
  have ht (z : Series ι (regular hk)) :
      ∑ x : ↥({i} : Finset Site) → A, linear (flag {i} x) z = z := by
    apply Series.ext
    intro d
    simp only [map_sum,term_linear]
    exact (label (hk := hk)).total _ _
  have hu : ∑ x : ↥({i} : Finset Site) → A, (label (hk := hk)).pull K {i} x f = f := by
    simp only [Reference.Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply]
    rw [sum_comm]
    simp only [← Finset.sum_smul,show ∀ y, (∑ x, (K.block {i} y).mass x) = 1 from
      fun y => (K.block {i} y).total,one_smul]
    exact (label (hk := hk)).total _ _
  rw [← ht (backward b T _),map_sum]
  simp_rw [h.insert_letter k ha hb hab hba hl]
  rw [← map_sum]
  exact congrArg (backward b U) ((show ∑ x : ↥({i} : Finset Site) → A, Series.embed
      ((label (hk := hk)).pull K {i} x f) = Series.embed f from by
    apply Series.ext
    intro d
    simp only [map_sum,term_embed]
    split <;> simp [hu]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
