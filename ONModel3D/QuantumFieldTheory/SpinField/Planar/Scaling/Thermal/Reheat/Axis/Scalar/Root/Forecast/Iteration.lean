module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Expansion
import Mathlib.Tactic.Linarith

/-! If an exterior correlation remains large, predict that exterior
test on the next layer and reduce the squared residual. After a fixed
number of layers the residual is small against all exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Scaling.Equator.Window
open Infrared Infrared.Moving
open NonGaussian
open Planar.Recovery (location)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Fixed.Gap.Report (Test)
open Finset

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D ε η c C : ℝ} {X : ℕ → Ω → ℝ}

def accurate (μ : ProbabilityMeasure Ω) (B : Finset Site) (X f : Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ Z : Ω → ℝ, Test Z 1 → DependsOn Z (B : Set Site) →
    |∫ σ, (X σ - f σ) * Z σ ∂μ.toMeasure| ≤ ε

def loss (μ : ProbabilityMeasure Ω) (X f : Ω → ℝ) : ℝ :=
  ∫ σ, (X σ - f σ)^2 ∂μ.toMeasure

def eligible (b : ℕ → Length.Band) (a : ℕ → Spacing) (X : ℕ → Ω → ℝ) (D : ℝ) : Prop :=
  ∀ᶠ k in atTop, Continuous (X k) ∧ DependsOn (X k) (layer (a k) (3/2) : Set Site) ∧
    (∫ σ, X k σ ^ 2 ∂(XY.freeState (b k)).toMeasure) ≤ D^2

variable (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (R : ℕ → ℕ) (hD : 0 < D) (hε : 0 < ε) (hX : eligible b a X D)

include h hg hη hc hC hD hε hX in
theorem iterate (n : ℕ) :
    ∃ (t : ℝ) (F : Finset Expansion), 3/2 ≤ t ∧ t < 2 ∧ ∀ᶠ k in atTop,
      ∃ p ∈ F, let f := evaluate hS (a k) (z k) p
               let μ := XY.freeState (b k)
               DependsOn f (layer (a k) t : Set Site) ∧ loss μ (X k) f ≤ D^2 ∧
               (accurate μ (Panel.outer a R k) (X k) f ε ∨
                loss μ (X k) f ≤ D^2 - n * (ε^2/4)) := by
  classical
  induction n with
  | zero =>
    refine ⟨3/2,{0},le_rfl,by norm_num,?_⟩
    filter_upwards [hX] with k hk
    refine ⟨0,mem_singleton_self _,?_⟩
    rw [map_zero]
    have hs : DependsOn (fun _ : Ω => (0:ℝ)) (layer (a k) (3/2) : Set Site) := fun _ _ _ => rfl
    refine ⟨hs,?_,Or.inr ?_⟩ <;> simpa only [loss,ContinuousMap.zero_apply,sub_zero,Nat.cast_zero,
      zero_mul] using hk.2.2
  | succ n ih =>
    obtain ⟨t,F,ht,ht',hF⟩ := ih
    obtain ⟨w,hw,hw'⟩ := exists_between ht'
    obtain ⟨N,Y,hY⟩ := menu hS h hg hη hc hC R (by linarith only [ht] : 1 ≤ t)
      hw hw'.le (show 0 < ε^2/(64*D^2) by positivity)
    let step := fun (p : Expansion) (j : Fin N) (s : ℝ) =>
      p + Finsupp.single (Y j) (s * (ε/2))
    let F' := F ∪ F.biUnion fun p => univ.biUnion fun j => ({-1,1} : Finset ℝ).image (step p j)
    refine ⟨w,F',ht.trans hw.le,hw',?_⟩
    filter_upwards [hX,hF,hY] with k hk hk' hy
    obtain ⟨p,hp,hpt,hl,hor⟩ := hk'
    let μ := XY.freeState (b k)
    let f := evaluate hS (a k) (z k) p
    let W (j : Fin N) := Moving.sample hS (a k) (z k) (Y j).row
    have hfw : DependsOn f (layer (a k) w : Set Site) :=
      hpt.mono (Finset.coe_subset.mpr (Ramp.ball_mono hw.le))
    by_cases ha : accurate μ (Panel.outer a R k) (X k) f ε
    · exact ⟨p,mem_union_left _ hp,hfw,hl,Or.inl ha⟩
    have hn := hor.resolve_left ha
    unfold accurate at ha
    push Not at ha
    obtain ⟨Z,hz,hzt,hcorr⟩ := ha
    have hXt : DependsOn (X k) (layer (a k) t : Set Site) :=
      hk.2.1.mono (Finset.coe_subset.mpr (Ramp.ball_mono ht))
    have hW (j : Fin N) : Test (W j) 1 :=
      ⟨(W j).continuous.measurable,fun _ => (Y j).bound _⟩
    obtain ⟨j,s,hs,hs'⟩ := risk_step μ hD hε hk.1 f.continuous hXt hpt hl hz hzt hcorr hy.1 hW
    have hmem : step p j s ∈ F' := mem_union_right _ (mem_biUnion.mpr ⟨p,hp,
      mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨s,hs,rfl⟩⟩⟩)
    have he : evaluate hS (a k) (z k) (step p j s) = f + (s*(ε/2)) • W j := by
      unfold step
      rw [map_add,evaluate_atom]
    have hl' : loss μ (X k) (f + (s*(ε/2)) • W j : Observable) ≤ loss μ (X k) f - ε^2/4 := hs'
    refine ⟨step p j s,hmem,?_⟩
    rw [he]
    refine ⟨?_,hl'.trans ((sub_le_self _ (by positivity)).trans hl),Or.inr ?_⟩
    · intro σ τ hστ
      change f σ + s*(ε/2) * W j σ = f τ + s*(ε/2) * W j τ
      have hwj : W j σ = W j τ := hy.2 j hστ
      rw [hfw hστ,hwj]
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact hl'.trans (sub_le_sub hn le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
