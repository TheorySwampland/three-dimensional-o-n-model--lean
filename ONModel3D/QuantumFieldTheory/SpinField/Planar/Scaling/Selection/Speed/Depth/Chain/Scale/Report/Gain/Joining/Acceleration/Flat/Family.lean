module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Passage
import Mathlib.Tactic.Positivity

/-! The family may be indexed by the parameter itself. The neighborhood
and the decay constant are chosen before selecting a member. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {ι E U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C b D γ L B : ℝ} {M : ℕ} {d : Data E U}
    {start : ℝ → U → E} {advance : ℝ → ℕ → E → E}
    (s : ι → Multi.Series U E) (hb : 0 < B) (h : ∀ i n, ‖(s i).terms n‖ ≤ B^n)
    (hj : ∀ i x, (s i).terms 1 (fun _ => (0,x)) = d.J x)

variable [CompleteSpace E] [CompleteSpace U] {P : AddSubgroup E} {Q : AddSubgroup U}
include hb h hj

theorem Sustains.solve_family (hs : Budget M C b D γ)
    (a : Input C b D γ L (fun _ => d) start advance)
    (hd : Sustains d P Q) (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set U))
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ∀ y ∈ Q, (s i).run t y ∈ P)
    (hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ∀ x ∈ P, advance t j x ∈ P) :
    ∃ K > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ∃ (v : U) (Y : ℕ → E),
      ‖v‖ ≤ K*‖t‖ ∧ (∀ j, ‖Y j‖ ≤ K*‖t‖*rate b D γ^j) ∧
        Background ((s i).run t) (advance t) v Y ∧ v ∈ Q ∧ ∀ j, Y j ∈ P := by
  obtain ⟨L',hL',r,_,hr⟩ := a.common_trials s hb h hj hs
  have hp := price_pos C hL'
  refine ⟨2*price C L',by positivity,?_⟩
  filter_upwards [hr,hi,hl] with t ht h₀ h₁ i
  obtain ⟨x,hx⟩ := (ht i).solve full
  have hm := hd.result (h₀ i) h₁ hP hQ hx
  obtain ⟨hv,hY,hy⟩ := (ht i).result hx
  simp only [mul_assoc] at hY ⊢
  exact ⟨_,_,hv.trans (le_mul_of_one_le_left (by positivity) one_le_two),hY,hy,
    hm.start,hd.field hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
