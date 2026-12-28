module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Test

/-! # Magnetic speed from the two averaged velocity tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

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
    eventually_ge_atTop (0:ℝ),eventually_room hξ hξ₁ hσ,
    Discrete.Cover.eventually_pairs ν p hξ hξ₁ hσ] with t hl hq hd hw hs ht hr hdist
  have he := Speed.error_pos ξ t
  let E := testError α d 1 B ξ (min γ ρ) t
  have hw' : C * error ξ t ^ γ ≤ max C D * E :=
    mul_le_mul (le_max_left ..) (power_test ht (min_le_left ..)) (by positivity)
      (hC.trans (le_max_left ..))
  have hs' : error ξ t ^ ρ ≤ E := power_test ht (min_le_right ..)
  obtain ⟨b,u,v,hf,hg⟩ := tests hν hl.1.pos hl.1.outer hq.1 hl.1.cells hr.1
    (word_room hl.1) (fun x hx => pair_room hl.1 (hdist x hx).1)
    hl.2.1 hl.2.2 (hw.mono hw')
    (hs.mono hν hD (by positivity) (le_max_right ..) hs')
  exact ⟨partition (spacing t) (width ξ (2*σ) t) (horizon (spacing t) (error ξ t ^ σ)) b,
    u,v,hd,hf,hg⟩

variable {S : LatticeFamily} {μ R β K : ℝ}

theorem CircuitBound.local_sensor (hw : CircuitBound ν U p i h ξ σ) :
    ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D := by
  obtain ⟨_,_,_,_,he⟩ := hw
  filter_upwards [he] with t ht
  obtain ⟨_,r,D,hU,_⟩ := ht
  exact ⟨r,D,hU⟩

/-- The choice of smoothing power may depend on the word. The clock
and the final exponent are common to the entire collection. -/
theorem bounds_of_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hη : 0 ≤ η) (hα : 0 < α) (hd : 0 < d)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hβξ : β < ξ) (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hc : ChangeBound U t₀ α d ξ)
    (h : ∀ (i : Separate.Test) (hn : 0 < i.n),
      (∀ j, Even (Finset.univ.filter fun l => i.l l = j).card) →
      ∀ h, 0 < h → h ≤ 1 → FixedRadius ν i h → ∃ σ, 0 < σ ∧
        CircuitBound ν U p i h ξ σ ∧ ShellBound ν U p i hn h t₀ η ξ σ) :
    ∀ i : Separate.Test, Speed.Bound (Speed.exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨u,V,_,hu,_,hV,_,hreg,_⟩ := Record.Axis.both_of_charge_history hν hμ hR hcharge
  refine (all_bounds_iff hν hS _ _ _).mpr ?_
  intro i hn he
  obtain ⟨r,hr,h₁,hi⟩ := Discrete.Cover.fixed_radius ν i
  obtain ⟨σ,hσ,hw,hs⟩ := h i hn he r hr h₁ hi
  obtain ⟨k,κ,L,C,ε,B,γ,hκ,hC,hε,hB,hγ,ht⟩ :=
    joint_eventually hν hξ (hδ.trans hδ₁) hσ hn hr h₁ hi hc hw hs
  exact Singular.bound_of_mesh hν hS hp i (Singular.word_summed hν i)
    (Singular.pair_summed hν (by linarith : 1 < 3 / 2 + u) hV hreg p k)
    hμ hR hcharge hσ hη hκ Discrete.Cover.interval_pos hC hα hd hε zero_lt_one
    hB hγ hξ hδ hδ₁ hβξ hK hv hw.local_sensor ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
