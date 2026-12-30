module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Height

/-! Average both errors on the same physical panel. The chain estimate
uses the empty magnetic word and the wall test is kept separate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (Budget charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel total)

private theorem double {F : Height.Label → ℝ} {B : ℝ} (hf : Budget F B) :
    Budget (fun η => 2 * F η) (2*B) :=
  ⟨fun η => mul_nonneg zero_le_two (hf.nonneg η),hf.integrable.const_mul _,
    by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.mean zero_le_two⟩

theorem panel_mean (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {N : Nets} {b : Bool} {w : Nets.Sample} {ν : Grid.Law}
      {W : Grid.Window} {z : Spacing → Spacing} {n r L : ℕ} {h d D K : ℝ}
      {A : Stokes.Potential} {R : Finset Site} {X : Observable},
      let x : Fin 0 → Point 2 := 0
      let s : Panel := ⟨N,b,w,ν,W,z,n,h,M,d,0,x,charge P β M⟩
      let Y := fun η => |recorded N b ν W n h M A R X (s.fresh η)|
      M ≤ (L:ℝ) → d ≤ 4 → 16*n ≤ r → s.Available D L → s.Domain A x R → Supported A d →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K) →
      WallTest r X → Continuous X → Integrable Y Height.law.toMeasure →
      (∫ η, Y η ∂Height.law.toMeasure) ≤ price W N.k d h K β M := by
  filter_upwards [Rigid.mesh_price P hβ,refresh_cost P hβ]
    with M hm ht N b w ν W z n r L h d D K A R X x s Y hL hd hr hs hR ho hK ha hx hc hi
  obtain ⟨F,hF,hD⟩ := hs.design hR (fun _ => 0) 0
  obtain ⟨G,hG,hg⟩ := wall_budget hs.toValid hd hr
  have h₁ := (Grid.one_le_dimension s.Label).trans hs.toValid.dimension
  have he : s.E = charge P β M := rfl
  rw [he] at hG
  have hw := ht hK.le h₁ hs.fraction (zero_le_one.trans (one_le_budget W N.k)) hG
  rw [he,charge,total] at hF
  unfold total at h₁
  have hs' := hm (a := rate W N.k) (B := budget W N.k) (m := s.m) (R := Price.span d)
    hK.le hs.fraction h₁ hL hF
  have hb := hw.add (double hs')
  refine (integral_mono hi hb.integrable fun η => ?_).trans hb.mean
  obtain ⟨hu,hp⟩ := hD η
  let f := hR.refresh η
  have hread := read_bound hs.free hu hx hc (Real.exp_pos (β/4*M)) (hG.nonneg η) hK ha
    (fun _ h => ho.motion h) (fun _ _ h _ => ho.line h _) (hg η)
    (f.plan s.ν s.z s.W) hp
  rw [f.value hs.free s.z s.W] at hread
  exact hread

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
