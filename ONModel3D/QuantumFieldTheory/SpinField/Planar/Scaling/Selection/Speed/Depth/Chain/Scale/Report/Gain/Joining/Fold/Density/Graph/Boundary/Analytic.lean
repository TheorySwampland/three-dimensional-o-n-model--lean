module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Equation

/-! Invert the delayed system on one neighborhood of the reference table. Its constant period is the identity, so the required inverse is the original measured border. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Chart.Phase (along geometric)
open scoped Topology _root_.Ring

variable {H G W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {o : V}
    [CompleteSpace W] {K : V → W →L[ℝ] W} {D : V → (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W}
    {M : V → G →L[ℝ] G} {Z : V → G →L[ℝ] W}

theorem analytic_inverse (hk : AnalyticAt ℝ K o) (hu : IsUnit (K o)) :
    AnalyticAt ℝ (fun x => (K x)⁻¹ʳ) o := by
  obtain ⟨u,hu⟩ := hu
  have h : AnalyticAt ℝ _root_.Ring.inverse (K o) := hu ▸ analyticAt_inverse u
  exact h.comp hk

section Blend

variable {A U : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem analytic_blend (P : H →L[ℝ] U →L[ℝ] U) (R : A →L[ℝ] U →L[ℝ] U)
    {f : V → H} {g : V → A} {d : V → U →L[ℝ] U}
    (hf : AnalyticAt ℝ f o) (hg : AnalyticAt ℝ g o) (hd : AnalyticAt ℝ d o) :
    AnalyticAt ℝ (fun x => P (f x) - (R (g x)).comp (d x)) o :=
  (compose_layer hf P).sub (Chart.analytic_comp (compose_layer hg R) hd)

end Blend

omit [CompleteSpace W] in
theorem analytic_twist (hk : AnalyticAt ℝ K o) (hd : AnalyticAt ℝ D o)
    (hm : AnalyticAt ℝ M o) :
    AnalyticAt ℝ (fun x => twist (K x) (D x) (M x)) o :=
  analytic_blend (H := Mtx) (A := Op) (U := Col) post pre hk hm hd

omit [CompleteSpace W] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem invertible_twist (hk : IsUnit (K o)) (D : V → (Act)) (h₀ : M o = 0) :
    IsUnit (twist (K o) (D o) (M o)) := by
  rw [h₀,twist_zero]
  exact post_unit hk

theorem analytic_correction (hk : AnalyticAt ℝ K o) (hu : IsUnit (K o))
    (hd : AnalyticAt ℝ D o) (hm : AnalyticAt ℝ M o) (h₀ : M o = 0)
    (hz : AnalyticAt ℝ Z o) :
    AnalyticAt ℝ (fun x => correction (K x) (D x) (M x) (Z x)) o := by
  have hs := analytic_inverse (analytic_twist hk hd hm) (invertible_twist hu D h₀)
  exact Chart.analytic_comp (analytic_inverse hk hu)
    (Flow.analytic_apply hd (Flow.analytic_apply hs (Chart.analytic_comp hk hz)))

theorem unit_near (hk : AnalyticAt ℝ K o) (hu : IsUnit (K o)) :
    ∀ᶠ x in 𝓝 o, IsUnit (K x) := hk.continuousAt (Units.isOpen.mem_nhds hu)

theorem corrected_near (hk : AnalyticAt ℝ K o) (hu : IsUnit (K o))
    (hd : AnalyticAt ℝ D o) (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    ∀ᶠ x in 𝓝 o, ∀ z, twist (K x) (D x) (M x)
      (z + (correction (K x) (D x) (M x) z).comp (M x)) = (K x).comp z := by
  have h₁ : ∀ᶠ x in 𝓝 o, IsUnit (K x) := hk.continuousAt (Units.isOpen.mem_nhds hu)
  have h₂ : ∀ᶠ x in 𝓝 o, IsUnit (twist (K x) (D x) (M x)) :=
    unit_near (analytic_twist hk hd hm) (invertible_twist hu D h₀)
  filter_upwards [h₁,h₂] with x ha hb
  exact solved ha hb

variable [CompleteSpace G]

omit [CompleteSpace W] in
theorem analytic_delayed {θ : ℝ} (ht : θ ∈ Set.Ioo (0:ℝ) 1)
    (e : ℕ → ℤ) (Y : ℕ → H →L[ℝ] W →L[ℝ] W)
    {p : V → H} (hp : AnalyticAt ℝ p o) (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun x => delayed θ e Y (p x) (charges θ (1+M x))) o := by
  have h : AnalyticAt ℝ (fun x => 1 + M x) o := analyticAt_const.add hm
  exact gather_analytic (Q := Corrections G) (A := Act) (fun j => kernel θ (e j) (Y j)) hp
    ((charges_one (period_small G ht)).comp_of_eq h (by rw [h₀,add_zero]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
