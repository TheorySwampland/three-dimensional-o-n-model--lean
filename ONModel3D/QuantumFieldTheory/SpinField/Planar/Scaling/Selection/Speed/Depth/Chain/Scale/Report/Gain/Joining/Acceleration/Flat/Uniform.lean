module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Adjoin
import Mathlib.Tactic.Linarith

/-! Adjoin the residual component once, then solve for every seed with the
same first column. The positive tilt estimate holds on the common ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi

open Filter
open scoped Topology

variable {ι E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ B : ℝ} {M : ℕ}
    {start : ℝ → U → E × V} {advance : ℝ → E × V → E × V}
    {J : U →L[ℝ] E} {S : E →L[ℝ] E} {d : Data E U}
    [CompleteSpace E] [CompleteSpace U] [CompleteSpace V]

theorem Law.flat_family (a : Law J S b γ start advance) (hh : d.Bounds C b D γ)
    (hC : 1 ≤ C) (hp : Budget M (C+1) b D γ) (hj : d.J = J) (hs : ∀ i, d.A i = S)
    (s : ι → Series U (E × V)) (hb : 0 < B) (h : ∀ i n, ‖(s i).terms n‖ ≤ B^n)
    (h₁ : ∀ i x, (s i).terms 1 (fun _ => (0,x)) = (J x,0))
    {P : AddSubgroup E} {Q : AddSubgroup U} {Z : AddSubgroup (E × V)}
    (hd : Sustains d P Q) (he : Enlarges P Z)
    (hz : IsClosed (Z : Set (E × V))) (hq : IsClosed (Q : Set U))
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ∀ y ∈ Q, (s i).run t y ∈ Z)
    (hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Z, advance t x ∈ Z) :
    ∃ K > (0:ℝ), ∀ R : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ∃ (v : U) (Y : ℕ → E × V),
      ‖v‖ ≤ K*‖t‖ ∧ (∀ j, ‖Y j‖ ≤ K*‖t‖*rate b D γ^j) ∧
      Y 0 = (s i).run t v ∧ (∀ j, Y (j+1) = advance t (Y j)) ∧
      v ∈ Q ∧ (∀ j, Y j ∈ Z) ∧ ∀ ℓ : U →L[ℝ] ℝ, ‖ℓ‖ ≤ R → 1/2 ≤ 1 + ℓ v := by
  obtain ⟨T,L,ht⟩ := a.input hh hC hp.pos hj hs
  have h₂ (i : ι) (x : U) :
      (s i).terms 1 (fun _ => (0,x)) = (d.adjoin (fun _ => T)).J x := by
    rw [h₁,← hj]
    rfl
  obtain ⟨K,hK,hk⟩ := Sustains.solve_family s hb h h₂ hp ht (hd.adjoin he _) hz hq hi
    (hl.mono fun _ hh _ => hh)
  refine ⟨K,hK,fun R => ?_⟩
  have hu : Tendsto (fun t : ℝ => R*(K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul K).const_mul R
  filter_upwards [hk,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t ht hu i
  obtain ⟨v,Y,hv,hY,⟨hi,hl⟩,hm,hy⟩ := ht i
  refine ⟨v,Y,hv,hY,hi,hl,hm,hy,fun ℓ hℓ => ?_⟩
  have hh' := (ℓ.le_opNorm v).trans
    ((mul_le_mul hℓ hv (norm_nonneg _) ((norm_nonneg _).trans hℓ)).trans hu)
  rw [Real.norm_eq_abs] at hh'
  linarith only [(abs_le.mp hh').1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi
end
