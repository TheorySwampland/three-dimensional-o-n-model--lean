module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.Price
import Mathlib.Tactic.Positivity

/-! A bound averaged over public heights for one exterior
wall test. The price pays both center choices and all output
normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (Budget charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward.Detector (marks)
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel total)
open Rigid.Special.WallFilter.Score (refresh_cost wall_budget wallCost cutoff)


def centerPrice (W : Grid.Window) (k n : ℕ) (d h K β M : ℝ) :=
  let C := Rigid.centerCost (rate W k) (budget W k) n
  let p := panelCost W k n d h K β M
  (p 0+(p 0+p 1)*C)/((h^4)^n)

def drift (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h : ℝ) {m : ℕ}
    (x v : Fin m → Point 2) (l : Fin m → Fin 2) (X : Observable) : ℝ :=
  ∑ i, ∫ σ, variation z (mesh n) h x l v i σ * X σ ∂ν.toMeasure

def defect (s : Panel) (A : Stokes.Potential) (v : Fin s.m → Point 2) (R : Finset Site)
    (l : Fin s.m → Fin 2) (X : Observable) (η : Height.Label) :=
  |drift s.ν s.z s.n s.h s.x v l X -
    recorded s.N s.b s.ν s.W s.n s.h s.M A R (X * product s.z (mesh s.n) s.h s.x l) (s.fresh η)|

private theorem scale_budget {F : Height.Label → ℝ} {K C : ℝ}
    (hf : Budget F K) (hc : 0 ≤ C) : Budget (fun η => F η * C) (K*C) :=
  ⟨fun η => mul_nonneg (hf.nonneg η) hc,hf.integrable.mul_const _,
    by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hf.mean hc⟩

theorem panel_mean (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {s : Panel} {r L : ℕ} {D K : ℝ} {A : Stokes.Potential}
      {R : Finset Site} {v : Fin s.m → Point 2} {X : Observable},
      s.E = charge P β M → M ≤ (L:ℝ) → s.d ≤ 4 → 16*s.n ≤ r →
      s.Available D L → s.Domain A v R → Supported A s.d →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K) →
      WallTest r X → Continuous X → ∀ l : Fin s.m → Fin 2,
      Integrable (defect s A v R l X) Height.law.toMeasure →
      (∫ η, defect s A v R l X η ∂Height.law.toMeasure) ≤
        centerPrice s.W s.N.k s.m s.d s.h K β M := by
  filter_upwards [panel_budget P hβ]
    with M hm s r L D K A R v X he hL hd hr hs hR ho hK ha hx hc l hi
  have hC : 1 ≤ Rigid.centerCost (rate s.W s.N.k) (budget s.W s.N.k) s.m :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (Posterior.momentCost_pos (rate_pos ..) (one_le_budget ..) _).le)
  obtain ⟨F,hF,hf⟩ := hm he hL hd hr hs hR ho hK ha (by simpa using zero_le_one.trans hC :
    |(0:ℝ)| ≤ _) l
  obtain ⟨G,hG,hg⟩ := hm he hL hd hr hs hR ho hK ha (by simpa using hC : |(1:ℝ)| ≤ _) l
  obtain ⟨_,_,hD⟩ := hs.design hR l 0
  have hb := hF.add (scale_budget (hF.add hG) (zero_le_one.trans hC))
  unfold centerPrice
  rw [le_div_iff₀' (pow_pos (pow_pos hs.fraction 4) _),← integral_const_mul]
  refine (integral_mono (hi.const_mul _) hb.integrable fun η => ?_).trans hb.mean
  let f := hR.refresh η
  have ht := (hD η).1
  have hread := external (f.plan s.ν s.z s.W) ht.bounds ht.spacing ht.rate ht.envelope hx hc
    f.motion (hf η) (hg η)
  erw [f.value hs.free s.z s.W (X * product s.z (mesh s.n) s.h s.x l)] at hread
  exact hread

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
