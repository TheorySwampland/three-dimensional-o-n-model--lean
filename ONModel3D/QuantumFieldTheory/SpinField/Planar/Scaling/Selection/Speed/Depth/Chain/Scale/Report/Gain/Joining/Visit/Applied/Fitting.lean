module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Physical

/-! Fix the same detector and error schedule throughout a neighborhood before taking the trial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw)
open scoped Topology

variable {Y : Type} {l : Filter Y} {Q : FieldLaw 2} {Δ : ℝ} {d : Y → ℝ} {K : Y → Kernel 2}

def Fitting (l : Filter Y) (Q : FieldLaw 2) (Δ : ℝ) (d : Y → ℝ) (K : Y → Kernel 2) : Prop :=
  ∃ (a : Schedule) (p : Seminorm ℝ (SpinTest 2)) (τ : ℝ)
    (I : Type) (_ : Fintype I) (s : Atlas.Resolution) (O : Atlas.Instrument s I),
    Continuous p ∧ 0 < τ ∧ 0 ≤ a.D ∧ a.d₀ < 3 - Δ ∧
    ∀ᶠ y in l, ∀ᶠ N in atTop, ∃ u : Sample O N,
      u.Fits a (normalizedLaw Q) p (3 - d y) τ (Moment.generate (K y))

theorem Fitting.calibrated (h : Fitting l Q Δ d K) (hd : Tendsto d l (𝓝 Δ)) :
    ∃ (p : Seminorm ℝ (SpinTest 2)) (C : ℝ),
    ∀ᶠ y in l, Calibrated (normalizedLaw Q) p C (Moment.generate (K y)) := by
  obtain ⟨a,p,τ,I,_,s,O,hp,ht,hD,h₀,hfit⟩ := h
  have hv : Tendsto (fun y => 3 - d y) l (𝓝 (3 - Δ)) := tendsto_const_nhds.sub hd
  refine ⟨p,a.ceiling,?_⟩
  filter_upwards [hv.eventually (lt_mem_nhds h₀),hfit] with y hy hf
  exact Calibrated.of_fits hy.le hp hD ht hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
