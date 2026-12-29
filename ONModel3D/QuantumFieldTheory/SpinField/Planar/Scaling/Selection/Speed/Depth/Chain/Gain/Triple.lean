module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Volume
import Mathlib.Tactic.FinCases

/-! Retain the true absolute weight on one wall and obtain both
copies of the distant magnetic prediction from the same parent
free cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

variable {H : ℝ} {L r s : ℕ} {x y z : Site} {F G : Observable}

private theorem weighted_pair {A : Observable} {D T : Finset Site}
    (hD : Updates betaChi D (freeCube L)) (hT : Updates betaChi T (freeCube L))
    (hd : Disjoint T (neighborhood D))
    (ha : Continuous A) (hf : Continuous F) (hg : Continuous G)
    (haD : DependsOn A (D : Set Site)ᶜ) (haT : DependsOn A (T : Set Site)ᶜ)
    (hS : DependsOn F (D : Set Site)) (hU : DependsOn G (T : Set Site)) :
    (∫ σ, A σ * (F σ * G σ) ∂(freeCube L).toMeasure) =
      ∫ σ, A σ * (wall betaChi D F σ * wall betaChi T G σ) ∂(freeCube L).toMeasure := by
  have h₁ : DependsOn (fun σ => A σ * G σ) (D : Set Site)ᶜ := by
    intro σ τ he
    exact congrArg₂ (· * ·) (haD he) (hU fun i hi => he i fun hu =>
      Finset.disjoint_left.mp hd hi (subset_neighborhood D hu))
  have h₂ : DependsOn (fun σ => A σ * wall betaChi D F σ) (T : Set Site)ᶜ := by
    intro σ τ he
    exact congrArg₂ (· * ·) (haT he) (wall_support betaChi hf hS fun i hi => he i fun hu =>
      Finset.disjoint_left.mp hd hu hi)
  have h := replace hD hf (ha.mul hg) h₁
  have k := replace hT hg (ha.mul (continuous_wall _ _ hf)) h₂
  simp only [Pi.mul_apply,mul_left_comm,mul_comm,mul_assoc] at h k ⊢
  exact h.trans k

theorem triple (hH : 0 < H) (hp : Pin H) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hf : Continuous F) (hu : DependsOn F (box r : Set Site))
    (hg : Continuous G) (hv : DependsOn G (box (s-1) : Set Site))
    (hx : translated x (box (4*r)) ⊆ box (4*L))
    (hy : translated y (box (4*s)) ⊆ box (4*L))
    (hz : translated z (box (4*s)) ⊆ box (4*L))
    (hxy : 4*r + 4*s < gap x y) (hxz : 4*r + 4*s < gap x z)
    (hyz : 4*s + 4*s < gap y z) :
    |∫ σ, |F (StatisticalMechanics.shift x σ)| *
      (G (StatisticalMechanics.shift y σ) * G (StatisticalMechanics.shift z σ))
        ∂(freeCube L).toMeasure| ≤
      H^3 * ((∫ σ, |F σ| ∂(freeCube r).toMeasure) * prediction G s ^ 2) := by
  have hb := IsBoundedObservable.of_continuous hg
  let P := wall betaChi (box (s-1)) G
  have hw : DependsOn P (box s : Set Site) :=
    (wall_dependsOn hs hb.1 (hv.mono (Finset.coe_subset.mpr
      (Cut.box_subset (Nat.sub_le s 1))))).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have ha {v : Site} (hd : 4*r + 4*s < gap x v) :
      DependsOn (fun σ => |F (StatisticalMechanics.shift x σ)|)
        (translated v (box (s-1)) : Set Site)ᶜ := by
    have hh := apart (show r+(s-1) < gap x v by omega)
    intro σ τ he
    exact congrArg abs (shift_dependsOn hu x fun i hi =>
      he i fun hj => Finset.disjoint_left.mp hh hi hj)
  have he := weighted_pair (updates hs hy) (updates hs hz)
    (separate (by omega : 2*(s-1)+1 < gap y z))
    (hf.comp (continuous_shift x)).abs (hg.comp (continuous_shift y)) (hg.comp (continuous_shift z))
    (ha hxy) (ha hxz) (shift_dependsOn hv _) (shift_dependsOn hv _)
  have hp' := IsBoundedObservable.of_continuous (continuous_wall betaChi (box (s-1)) hg)
  have h₁ (i : Fin 3) : 1 ≤ ![r,s,s] i := by
    fin_cases i
    · exact hr
    · exact hs
    exact hs
  have h₂ (i : Fin 3) : IsBoundedObservable (![F,P,P] i) := by
    fin_cases i
    · exact IsBoundedObservable.of_continuous hf
    · exact hp'
    exact hp'
  have h₃ (i : Fin 3) : DependsOn (![F,P,P] i) (box (![r,s,s] i) : Set Site) := by
    fin_cases i
    · exact hu
    · exact hw
    exact hw
  have h₄ (i j : Fin 3) (hne : i ≠ j) :
      4*(![r,s,s] i) + 4*(![r,s,s] j) < gap (![x,y,z] i) (![x,y,z] j) := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hxy
    · exact hxz
    · rw [gap_symm,add_comm]; exact hxy
    · exact (hne rfl).elim
    · exact hyz
    · rw [gap_symm,add_comm]; exact hxz
    · rw [gap_symm]; exact hyz
    exact (hne rfl).elim
  have h₅ (i : Fin 3) : translated (![x,y,z] i) (box (4*(![r,s,s] i))) ⊆ box (4*L) := by
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  have h := product hH hp ![r,s,s] ![x,y,z] ![F,P,P] h₁ h₂ h₃ h₄ h₅
  refine (congrArg abs he).trans_le (abs_integral_le_integral_abs.trans ?_)
  rw [prediction_wall hb.1]
  change (∫ σ, |(|F (StatisticalMechanics.shift x σ)|) *
    (gibbsAverage _ (G ∘ StatisticalMechanics.shift y) σ *
      gibbsAverage _ (G ∘ StatisticalMechanics.shift z) σ)|
      ∂(freeCube L).toMeasure) ≤ _
  rw [← gibbsAverage_shift hb.1,← gibbsAverage_shift hb.1]
  simpa only [Fin.prod_univ_three,Fintype.card_fin,P,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Function.comp_apply,abs_mul,abs_abs,pow_two,mul_assoc]
    using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
