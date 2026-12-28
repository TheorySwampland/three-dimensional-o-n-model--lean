module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Layout

/-! # A joint shell bound from the signed lattice probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace.Source.Local (Supported samples Probe)
open Discrete.Cover (Law Layout Template partition levels interval horizon wordRadius
  pairRadius FixedRadius Sizes)
open Speed (spacing error)
open Discrete (Raw price signal changeError testError)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {p : RealTest} {i : Separate.Test}
    {U : ℝ → Raw} {h σ ε A B α d ξ γ C t₀ t κ L : ℝ} {m M k : ℕ}

theorem joint_of_layout (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < i.n)
    (hM : 0 < M) (ho : 8 * wordRadius (spacing t) h ≤ M) (hq : 0 < width ξ σ t)
    (hf : ∀ x ∈ points ν (spacing t) i, Layout m (wordRadius (spacing t) h) M x)
    (hg : ∀ x ∈ nodes ν (spacing t) (scale ξ σ t) p (width ξ σ t),
      Layout m (pairRadius (spacing t) h x) M x)
    (hd : ∀ j ∈ levels (spacing t) m M, ∀ s ≥ t₀, |s - t| ≤ j * interval + L →
      price (U t - U s) s ≤ changeError α d ε B ξ t)
    (hw : Circuits ν (spacing t) (U t) p i (scale ξ σ t) (width ξ σ t) h M C
      (testError α d A B ξ γ t))
    (hs : Shell ν (spacing t) (U t) p i hn (scale ξ σ t) (width ξ σ t) h k m M
      t₀ t κ L C (testError α d A B ξ γ t)) :
    Singular.Joint ν U p i (Singular.word ν i.n) (Singular.pair ν k)
      t₀ α d ε A B ξ γ κ interval L C σ t := by
  obtain ⟨D,r,F,hU,h₁,h₂,hword,hpair⟩ := hw
  obtain ⟨b,u,v,hu,hv⟩ := hs hM
  rw [mainProbe,← Equator.Trace.Source.Local.aggregate_word hν hU h₁] at hword
  refine ⟨partition (spacing t) m M b,u,v,hd,
    test hν hU hn hM (fun _ hx => Tail.mem_points.mpr hx) hf hword hu,
    pairWindow (spacing t) m M hM h,fun x hx => ?_,?_,hv⟩
  · exact (hg x hx).coordinates (spacing t) (by decide) (pairField (spacing t) h) b
  have he := pairProbe_work (A := jointPotential (spacing t) h) hν hU h₂ hq
    (fun x hx => pairWindow_rigid hM ho (hg x hx))
    (fun x _ => pairField_curl _ _ x)
    (fun x hx => pairPotential_support _ (hg x hx) ho) (fun _ => 0)
  have ha := mul_pos two_pos (show 0 < (spacing t).val from (spacing t).property)
  rw [referenceProbe,← he,abs_mul,abs_of_pos ha,mul_le_mul_iff_right₀ ha] at hpair
  exact hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
