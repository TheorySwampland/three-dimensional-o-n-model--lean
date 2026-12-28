module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Layout

/-! # Independent power bounds for the signed packets and the shell residual -/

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

variable {η : ℝ}

/-- Only occupied shells contribute to the comparison of two sensors. -/
def ChangeBound (U : ℝ → Raw) (t₀ α d ξ : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ L : ℝ, ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧ ∀ᶠ t in atTop,
    ∀ j ∈ levels (spacing t) (width ξ (2*σ) t) (horizon (spacing t) (error ξ t ^ σ)),
      ∀ s ≥ t₀, |s - t| ≤ j * interval + L → price (U t - U s) s ≤ changeError α d ε B ξ t

def CircuitBound (ν : Law) (U : ℝ → Raw) (p : RealTest) (i : Separate.Test)
    (h ξ σ : ℝ) : Prop :=
  ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ t in atTop,
    Circuits ν (spacing t) (U t) p i (scale ξ σ t) (width ξ σ t) h
      (horizon (spacing t) (error ξ t ^ σ)) C (error ξ t ^ γ)

def ShellBound (ν : Law) (U : ℝ → Raw) (p : RealTest) (i : Separate.Test)
    (hn : 0 < i.n) (h t₀ η ξ σ : ℝ) : Prop :=
  ∃ (k : ℕ) (κ L C γ : ℝ), η < κ ∧ 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ t in atTop,
    Shell ν (spacing t) (U t) p i hn (scale ξ σ t) (width ξ σ t) h k
      (width ξ (2*σ) t) (horizon (spacing t) (error ξ t ^ σ))
      t₀ t κ L C (error ξ t ^ γ)

theorem power_test {ρ : ℝ} (ht : 0 ≤ t) (hg : ρ ≤ γ) :
    error ξ t ^ γ ≤ testError α d A B ξ ρ t := by
  have hm := Construction.reportScale_pos α d (Equator.Peak.Wall.terminal t)
  have he := Speed.error_pos ξ t
  have ha : 0 < (spacing t).val := (spacing t).property
  unfold testError
  exact (Real.rpow_le_rpow_of_exponent_ge he (Speed.error_le_one ht ξ) hg).trans
    (le_add_of_nonneg_left (by positivity))

theorem joint_eventually (hν : IsFreeBoundaryState betaChi ν)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hn : 0 < i.n)
    (hh : 0 < h) (hu : h ≤ 1) (hi : FixedRadius ν i h)
    (hc : ChangeBound U t₀ α d ξ) (hw : CircuitBound ν U p i h ξ σ)
    (hs : ShellBound ν U p i hn h t₀ η ξ σ) :
    ∃ (k : ℕ) (κ L C ε B γ : ℝ), η < κ ∧ 0 ≤ C ∧ 0 < ε ∧ 0 ≤ B ∧ 0 < γ ∧
      ∀ᶠ t in atTop, Singular.Joint ν U p i (Singular.word ν i.n) (Singular.pair ν k)
        t₀ α d ε 1 B ξ γ κ interval L C σ t := by
  obtain ⟨C,γ,hC,hγ,hw⟩ := hw
  obtain ⟨k,κ,L,D,ρ,hκ,hD,hρ,hs⟩ := hs
  obtain ⟨ε,B,hε,hB,hc⟩ := hc σ hσ L
  refine ⟨k,κ,L,max C D,ε,B,min γ ρ,hκ,hC.trans (le_max_left ..),hε,hB,lt_min hγ hρ,?_⟩
  filter_upwards [hi.layout p hξ hξ₁ hσ hh hu,width_bounds hξ hξ₁ hσ,hc,hw,hs,
    eventually_ge_atTop (0:ℝ)] with t hl hq hd hw hs ht
  have he := Speed.error_pos ξ t
  exact joint_of_layout hν hn hl.1.pos hl.1.outer hq.1 hl.2.1 hl.2.2 hd
    (hw.mono hC (by positivity) (le_max_left ..) (power_test ht (min_le_left ..)))
    (hs.mono hν hD (by positivity) (le_max_right ..) (power_test ht (min_le_right ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
