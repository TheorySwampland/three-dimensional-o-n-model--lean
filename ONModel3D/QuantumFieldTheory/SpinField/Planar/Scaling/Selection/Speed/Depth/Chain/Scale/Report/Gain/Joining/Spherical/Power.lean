module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
public import NonzeroQFT.MomentBound

/-! A common calibration envelope on the microscopic experiments bounds each prescribed even derivative at the limiting parameter, without any uniform lower bound on Laplace radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Reference Real
open scoped Topology

variable {p : Seminorm ℝ (SpinTest 2)} {C : ℝ} {G : Source} {μ : FieldLaw 2}

def envelope (C : ℝ) := exp (1/2) * (C * exp 1)

theorem Experiment.power (e : Experiment Q p C G) (h : Generates G μ)
    (f : SpinTest 2) (m : ℕ) :
    iteratedDeriv (m*2) (G f) 0 ≤ (2*m).factorial * (envelope C + envelope C) * p f ^ (2*m) := by
  obtain ⟨I,X,hI,hX,d,M,L,hC,he,_⟩ := e
  have hc := L.nonneg.trans hC
  have hr := L.ratio_bound.mono fun _ hn f hf => (hn f hf).trans
    (mul_le_mul_of_nonneg_right hC (exp_pos 1).le)
  have hb := L.small.bounded (mul_nonneg hc (exp_pos _).le) hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let U (n : ℕ) := (d.trial Q (n+N)).law
  have ht : Tendsto U atTop (𝓝 μ) :=
    (L.tendsto (reidentify h he)).comp (tendsto_add_atTop_nat N)
  have hq (n : ℕ) : Bounded p (envelope C) (U n) := hN _ (Nat.le_add_left _ _)
  let X₀ (ω : Field 2) := (ω f)^m
  have hi (n) : Integrable (fun ω => X₀ ω ^ 2) (U n).toMeasure ∧
      (∫ ω, X₀ ω ^ 2 ∂(U n).toMeasure) ≤
        (2*m).factorial * (envelope C + envelope C) * p f ^ (2*m) := by
    simpa only [X₀,← pow_mul,Nat.mul_comm m 2] using (hq n).even m f
  have hx : Continuous X₀ := by unfold X₀; fun_prop
  rw [← h.moment]
  simp_rw [pow_mul _ m 2]
  exact (NonzeroQFT.integrable_sq_and_integral_le_of_tendsto ht hx
    (fun n => (hi n).1) (fun n => (hi n).2)).2

theorem power_bound {J : Type*} {l : Filter J} {F : J → Source} {P : J → FieldLaw 2}
    (h : ∀ᶠ i in l, Generates (F i) (P i) ∧ Experiment Q p C (F i)) : PowerBound l F := by
  intro f m
  exact ⟨_,h.mono fun _ hi => hi.2.power hi.1 f m⟩

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
