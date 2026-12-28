module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! A Gibbs update on the inner wall and one cut bound every positive remote tilt by the zero-field prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open NonGaussian.Threshold (betaChi_pos)

variable {C A : ℝ} {L : ℕ} {D : Finset Site} {y : Site} {X H : Observable}

theorem two (hC : 0 < C) (hA : 0 < A) (hL : 1 ≤ L)
    (hy : move y (box (8*L)) ⊆ D)
    (hc : Cost betaChi (box (4*L)) (box L) (cubeWall (4*L)) C)
    (ha : Cost betaChi (outer D y L) (far D y L) (move y (cubeWall (4*L+1))) A)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box L : Set Site))
    (hH : IsBoundedObservable H) (hh : DependsOn H (far D y L : Set Site)) :
    (∫ σ, |X (shift y σ)| * |H σ| ∂(Report.freeLaw D).toMeasure) ≤
      C * A * ((∫ σ, |X σ| ∂(freeCube L).toMeasure) *
        ∫ σ, |H σ| ∂(Report.freeLaw (outer D y L)).toMeasure) := by
  let o : ↥D := ⟨y+0,hy ((mem_move y 0).mpr (origin_mem _))⟩
  let cost (b : Bool) := if b then C else A
  let F (b : Bool) := if b then (X ∘ shift y) else H
  have hp (b : Bool) : 0 < cost b := by cases b <;> simp [cost,hC,hA]
  have he (b : Bool) : Cost betaChi (domain D y L b) (observed D y L b) (wall y L b)
      (cost b) := by
    cases b
    · exact ha
    exact hc.move_by y

  have hF (b : Bool) : IsBoundedObservable (F b) := by
    cases b
    · exact hH
    exact hX.translate y
  have hS (b : Bool) : DependsOn (F b) (observed D y L b : Set Site) := by
    cases b
    · exact hh
    exact shift_dependsOn hx y
  have ht := (family hL hy).bounded_estimate betaChi_pos.le o hp he hF hS
  have hs := shifted_integral (F := fun σ => |X σ|) (continuous_abs.measurable.comp hX.1) y (box (4*L))
  simp only [Fintype.prod_bool, cost, F, domain, Bool.false_eq_true, ↓reduceIte,
    Function.comp_apply, hs] at ht
  exact ht

theorem prediction_bound (hC : 0 < C) (hA : 0 < A) (hL : 1 ≤ L)
    (hy : move y (box (8*L)) ⊆ D)
    (hc : Cost betaChi (box (4*L)) (box L) (cubeWall (4*L)) C)
    (ha : Cost betaChi (outer D y L) (far D y L) (move y (cubeWall (4*L+1))) A)
    (hX : Continuous X) (hx : DependsOn X (box (L-1) : Set Site))
    (hH : Continuous H) (hh : DependsOn H (far D y L : Set Site)) (hp : ∀ σ, 0 ≤ H σ) :
    |∫ σ, X (shift y σ) * H σ ∂(Report.freeLaw D).toMeasure| ≤
      C * A * (prediction X L * ∫ σ, H σ ∂(Report.freeLaw (outer D y L)).toMeasure) := by
  have hb : IsBoundedObservable X := .of_continuous hX
  have hf : IsBoundedObservable H := .of_continuous hH
  have hn : neighborhood (move y (box (L-1))) ⊆ D :=
    (moved_neighborhood y _).trans ((moved_box y (by omega)).trans hy)

  have hremote : DependsOn H (↑(move y (box (L-1))) : Set Site)ᶜ :=
    hh.mono fun _ he hn' => (Finset.mem_sdiff.mp he).2
      (moved_box y (by omega : L-1 ≤ 8*L) hn')
  have he := Report.integral_free_update hn (X := X ∘ shift y) (hb.translate y) hf hremote
  rw [← gibbsAverage_shift hb.1] at he
  have hg : IsBoundedObservable (gibbsAverage (box (L-1)) X) :=
    .of_continuous (Shell.continuous_gibbsAverage hb hx)
  have hd := (wall_dependsOn hL hb.1 (dependsOn_box_mono (Nat.sub_le L 1) hx)).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hu := two hC hA hL hy hc ha hg hd hf hh
  simp only [Function.comp_apply] at he
  rw [he, prediction_wall hb.1]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul, abs_of_nonneg (hp _)] at hu ⊢
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior
end
