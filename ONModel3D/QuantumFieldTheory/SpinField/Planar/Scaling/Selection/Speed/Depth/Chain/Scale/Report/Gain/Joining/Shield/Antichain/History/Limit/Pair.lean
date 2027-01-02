module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Discrepancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Limit

/-! Select the two measured readings together after the finite chart is large enough. Both errors are allowed to vanish along the physical family of boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Filter
open scoped Topology Classical

theorem select_pair (P : ℕ → ℝ → ℝ → Prop) (x z u v : ℕ → ℝ) {r : ℝ}
    (hz : Tendsto z atTop (𝓝 r)) (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ a b, P n a b ∧ |x n - a| ≤ u n ∧ |b - z n| ≤ v n) :
    ∃ a b : ℕ → ℝ, Tendsto b atTop (𝓝 r) ∧
      Tendsto (fun n => x n - a n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (a n) (b n) := by
  let R (n : ℕ) (p : ℝ × ℝ) := P n p.1 p.2 ∧ |x n - p.1| ≤ u n ∧ |p.2 - z n| ≤ v n
  let p (n : ℕ) : ℝ × ℝ := if hn : ∃ y, R n y then hn.choose else 0
  have hp : ∀ᶠ n in atTop, R n (p n) := by
    filter_upwards [h] with n hn
    obtain ⟨a,b,ha⟩ := hn
    have he : ∃ y, R n y := ⟨(a,b),ha⟩
    dsimp only [p]
    rw [dite_eq_left he]
    exact he.choose_spec
  refine ⟨fun n => (p n).1,fun n => (p n).2,?_,?_,hp.mono fun _ h₀ => h₀.1⟩
  · have ht : Tendsto (fun n => (p n).2 - z n) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv)
      filter_upwards [hp] with n hn
      rw [Real.norm_eq_abs]
      exact hn.2.2
    have hb := ht.add hz
    rw [zero_add] at hb
    exact hb.congr fun _ => sub_add_cancel _ _
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hu)
  filter_upwards [hp] with n hn
  rw [Real.norm_eq_abs]
  exact hn.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
