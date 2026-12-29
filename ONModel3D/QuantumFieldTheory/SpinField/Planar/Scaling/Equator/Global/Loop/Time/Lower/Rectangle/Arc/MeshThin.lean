module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A compact part of a curve that lies in an open window stays
inside that window when the column is given a small positive width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set
open UniqueCFT.Entropy.Sweep

private theorem column_closed (f : Curve) (w d : ℝ) : IsClosed (Column f w d) :=
  (isClosed_le (Complex.continuous_re.sub ((f.continuous_line d).comp Complex.continuous_im)).abs
    continuous_const).inter (isClosed_le Complex.continuous_im.abs continuous_const)

theorem column_compact {K : Set ℂ} (hK : IsCompact K) (f : Curve) {d : ℝ} (_hd : 0 < d) :
    IsCompact (K ∩ Column f 0 d) :=
  hK.inter_right (column_closed f 0 d)

theorem column_near {K X : Set ℂ} (hK : IsCompact K) (f : Curve) {d : ℝ} (hd : 0 < d)
    (hx : IsOpen X) (hi : K ∩ Column f 0 d ⊆ X) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∃ A : Set ℂ,
      Window A ∧ closure A ⊆ X ∧ K ∩ Column f w d ⊆ A := by
  let T := K ∩ ({z : ℂ | |z.im| ≤ 2*d} ∩ Xᶜ)
  let g (z : ℂ) := |z.re-f.line d z.im|
  have hT : IsCompact T := hK.inter_right
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter hx.isClosed_compl)
  have hG : Continuous g :=
    (Complex.continuous_re.sub ((f.continuous_line d).comp Complex.continuous_im)).abs
  have hWidth : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ K ∩ Column f w d ⊆ X := by
    rcases T.eq_empty_or_nonempty with he|hn
    · refine ⟨1/2,by norm_num,by norm_num,fun z hz => ?_⟩
      by_contra hz'
      have hzT : z ∈ T := ⟨hz.1,hz.2.2,hz'⟩
      rw [he] at hzT
      exact hzT.elim
    · obtain ⟨z,hz,hmin⟩ := hT.exists_isMinOn hn hG.continuousOn
      have hpos : 0 < g z := by
        apply lt_of_not_ge
        intro hzero
        exact hz.2.2 (hi ⟨hz.1,⟨by simpa only [zero_mul] using hzero,hz.2.1⟩⟩)
      let w := min (1/2) (g z/(2*d))
      have hw : 0 < w := lt_min (by norm_num) (div_pos hpos (by positivity))
      have hwd : w*d < g z := by
        have hw' : w ≤ g z/(2*d) := min_le_right ..
        have hh := (le_div_iff₀ (show 0 < 2*d by positivity)).mp hw'
        linarith only [hh,hpos]
      refine ⟨w,hw,(min_le_left _ _).trans_lt (by norm_num),fun q hq => ?_⟩
      by_contra hq'
      have hqT : q ∈ T := ⟨hq.1,hq.2.2,hq'⟩
      exact hwd.not_ge ((hmin hqT).trans hq.2.1)
  obtain ⟨w,hw,hw',hA⟩ := hWidth
  let A := K ∩ Column f w d
  have hAc : IsCompact A := hK.inter_right (column_closed f w d)
  exact ⟨w,hw,hw',A,⟨hAc.isClosed.measurableSet,hAc.isBounded⟩,
    by simpa only [hAc.isClosed.closure_eq] using hA,Subset.rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
