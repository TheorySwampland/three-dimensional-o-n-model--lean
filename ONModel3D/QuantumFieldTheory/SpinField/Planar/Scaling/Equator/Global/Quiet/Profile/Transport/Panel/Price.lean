module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Height
import Mathlib.Tactic.Positivity

/-! Average each centering choice over refreshed detector heights.
Use the same clipping threshold as in the unmarked comparison. -/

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

def panelCost (W : Grid.Window) (k n : ℕ) (d h K β M c : ℝ) :=
  let C := readCost (rate W k) (budget W k) c n
  wallCost (total k n d h) h K (C/4) β M + Shell.price W k n d h K β M

theorem power_le {a B K R D h E : ℝ} {n N : ℕ}
    (hh : 0 < h) (hs : h ≤ 1) (hK : 0 ≤ K) :
    reportCost a B K R D h E n N ≤ Rigid.amplitude a B n K R D h *
      (Real.sqrt (Real.sqrt E) + Real.exp (-((N:ℝ)^2)/4)) := by
  have := Rigid.constant_pos a B n
  unfold reportCost Rigid.amplitude
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact pow_le_pow_right₀ (one_le_inv₀ hh |>.mpr hs) (Nat.le_add_right ..)

theorem panel_budget (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {s : Panel} {r L : ℕ} {D K c : ℝ} {A : Stokes.Potential}
      {R : Finset Site} {v : Fin s.m → Point 2},
      s.E = charge P β M → M ≤ (L:ℝ) → s.d ≤ 4 → 16*s.n ≤ r →
      s.Available D L → ∀ hR : s.Domain A v R, Supported A s.d →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K) →
      |c| ≤ Rigid.centerCost (rate s.W s.N.k) (budget s.W s.N.k) s.m →
      ∀ l : Fin s.m → Fin 2,
      ∃ F, Budget F (panelCost s.W s.N.k s.m s.d s.h K β M c) ∧
        ∀ η, Tested s.ν r ((hR.refresh η).plan s.ν s.z s.W) (marks _ l) c (F η) := by
  filter_upwards [Rigid.mesh_price P hβ,refresh_cost P hβ]
    with M hm ht s r L D K c A R v he hL hd hr hs hR ho hK ha hc l
  obtain ⟨F,hF,hD⟩ := hs.design hR l c
  obtain ⟨G,hG,hg⟩ := wall_budget hs.toValid hd hr
  have h₁ := (Grid.one_le_dimension s.Label).trans hs.toValid.dimension
  rw [he] at hG
  let C := readCost (rate s.W s.N.k) (budget s.W s.N.k) c s.m
  have hC : 0 ≤ C := by unfold C readCost; positivity
  have hw := ht hK.le h₁ hs.fraction (by positivity : 0 ≤ C/4) hG
  rw [he,charge,Shell.total] at hF
  unfold Shell.total at h₁
  have hs' := hm (a := rate s.W s.N.k) (B := budget s.W s.N.k) (m := s.m) (R := Response.Price.span s.d)
    hK.le hs.fraction h₁ hL hF
  refine ⟨_,hw.add hs',?_⟩
  intro η X hx
  obtain ⟨hu,hp⟩ := hD η
  let f := hR.refresh η
  obtain ⟨hi,hib⟩ := read hs.free hu hx (Real.exp_pos (β/4*M)) (hG.nonneg η) hK hc ha
    (fun _ h => ho.motion h) (fun _ _ h _ => ho.line h _) (hg η)
    (f.plan s.ν s.z s.W) hp (f.clear s.ν s.z s.W l)
  refine ⟨hi,hib.trans (add_le_add ?_ (power_le hu.spacing hu.small hK.le))⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
