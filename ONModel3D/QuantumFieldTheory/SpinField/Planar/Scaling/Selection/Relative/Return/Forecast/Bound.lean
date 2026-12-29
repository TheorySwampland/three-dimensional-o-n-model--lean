module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit
import Mathlib.Tactic.Linarith

/-! Compare a pair of tests through the two actual reports. The
first screen separates one test from the other. The second separates
the other test from the exact sites of the first report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Magnetic (Sample On)
open Equator.Window.Bridge.Relative (forecast measurable_forecast forecast_on)
open Equator.Window.Ramp.Shell.Fisher (replaceState measurable_replaceState sample_integral)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Q : Finset Site} {D : Finset White.Tag}
    {f g : Ramp.Channel.Field → ℝ} {m : Sample → ℝ}

local notation "μ" => Magnetic.law ν X ∅
local notation "readout" => forecast ν X U J D ∅

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Bridge (Layout UsesPins)
open Equator.Window.Bridge.Channel (Data)

variable {Λ : Finset Site} {K : Type} [Fintype K] {A : Bridge.Channel ↥Λ K}
    (l : Layout A X D) (σ₀ : SpinConfiguration 2)

local notation "G" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ J
local notation "vol" => volumeLaw betaChi Λ 0 σ₀
local notation "π" => Magnetic.law vol X ∅
local notation "θ" => White.law vol X

open Equator.Window.Bridge (panel tags tags_read)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

def bare (Λ J : Finset Site) (X : ℝ) (f g : Ramp.Channel.Field → ℝ) :=
  Flow.energy (panel empty X (empty_subset Λ)) (freeGraph betaChi_pos.le Λ)
    (observedSites Λ J) (localize Λ f) (localize Λ g)

variable {L R : Ramp.Panel}

def joined (L : Ramp.Panel) (X : ℝ) (h : L.support ⊆ Λ) :
    Layout ((panel empty X (empty_subset Λ)).join (panel L X h)) X (tags L) := by
  have h₀ := (Layout.of_panel empty X (empty_subset Λ)).join
    (Layout.of_panel L X h) (Bridge.tags_apart (disjoint_empty_left _))
  rw [show tags empty = ∅ by simp [tags,empty],empty_union] at h₀
  exact h₀

private theorem located (h : L.support ⊆ U) : ∀ i ∈ tags L, i.1 ∈ U := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact h hx

variable {d : ℝ}

private theorem first (hν : ResamplesWindow betaChi U vol) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hp : P ⊆ U \ (J ∪ Q)) (hq : Q ⊆ U) (hl : L.support ⊆ U)
    (hf : Continuous f) (hF : ∀ x, |f x| ≤ 1)
    (hf' : DependsOn f ((J ∪ P : Finset Site) : Set Site))
    (hg : Continuous g) (hG : ∀ x, |g x| ≤ 1)
    (hg' : DependsOn g ((J ∪ Q : Finset Site) : Set Site)) (hd : 0 < d)
    (he : 2*cmi (White.H vol X) (truth Q) (truth J ∪ L.read) (truth P) ≤ d^2) :
    Flow.energy ((panel empty X (empty_subset Λ)).join (panel L X (hl.trans hu))) G T
      (localize Λ f) (localize Λ g) ≤ d := by
  have h₁ := hf'.mono (coe_subset.mpr (union_subset hj (hp.trans sdiff_subset)))
  have h₂ := hg'.mono (coe_subset.mpr (union_subset hj hq))
  rw [compare (joined L X (hl.trans hu)) σ₀ hν hu hj (located hl) hf hF h₁ hg hG h₂]
  exact residual hν hj hq hp (located hl) hf.measurable hF hf' hg.measurable hG hg' hd.le
    (by rwa [White.labels,tags_read])

private theorem second (hν : ResamplesWindow betaChi U vol) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hq : Q ⊆ U \ (J ∪ L.support))
    (hl : L.support ⊆ U) (hr : R.support ⊆ U)
    (hg : Continuous g) (hG : ∀ x, |g x| ≤ 1)
    (hg' : DependsOn g ((J ∪ Q : Finset Site) : Set Site))
    (he : 2*cmi (White.H vol X) (truth L.support) (truth J ∪ R.read) (truth Q) ≤ d^2) :
    let B := (panel empty X (empty_subset Λ)).join (panel R X (hr.trans hu))
    let E := localize Λ g
    Flow.energy B G T E E - Flow.energy (B.join (panel L X (hl.trans hu))) G T E E ≤ d^2 := by
  intro B E
  have hi : T ⊆ observedSites Λ (J ∪ L.support) := by
    intro i hx
    simp only [NonGaussian.Bridge.Prediction.mem_observedSites] at *
    exact mem_union_left _ hx
  have he' (i) : (panel L X (hl.trans hu)).atSite i ∈ observedSites Λ (J ∪ L.support) :=
    (NonGaussian.Bridge.Prediction.mem_observedSites ..).mpr (mem_union_right _ i.1.property)
  have h₂ := hg'.mono (coe_subset.mpr (union_subset hj (hq.trans sdiff_subset)))
  have hc : Continuous E := localize_cont Λ hg
  have hb : ∀ σ, |E σ| ≤ 1 := fun _ => hG _
  rw [Flow.gain_eq _ _ _ _ hc hb]
  refine le_trans (sub_le_sub (Flow.pin B (panel L X (hl.trans hu)) G T hi he' hc hb) le_rfl) ?_
  unfold B E
  rw [square (joined R X (hr.trans hu)) σ₀ hν hu (union_subset hj hl) (located hr) hg hG h₂,
    square (joined R X (hr.trans hu)) σ₀ hν hu hj (located hr) hg hG h₂]
  exact (gain (X := X) hν hj hl hq (located hr) hg.measurable hG hg').trans
    (by rwa [White.labels,tags_read])

theorem bound (hν : ResamplesWindow betaChi U vol) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hp : P ⊆ U \ (J ∪ Q)) (hq : Q ⊆ U \ (J ∪ L.support))
    (hl : L.support ⊆ U) (hr : R.support ⊆ U)
    (hf : Continuous f) (hF : ∀ x, |f x| ≤ 1)
    (hf' : DependsOn f ((J ∪ P : Finset Site) : Set Site))
    (hg : Continuous g) (hG : ∀ x, |g x| ≤ 1)
    (hg' : DependsOn g ((J ∪ Q : Finset Site) : Set Site)) (hd : 0 < d)
    (ha : 2*cmi (White.H vol X) (truth Q) (truth J ∪ L.read) (truth P) ≤ d^2)
    (hb : 2*cmi (White.H vol X) (truth L.support) (truth J ∪ R.read) (truth Q) ≤ d^2)
    {b : (↥L.support × Fin 2) → (↥R.support × Fin 2) → ℝ}
    (hc : Flow.tripleBound (panel L X (hl.trans hu)) (panel R X (hr.trans hu)) G T
      (panel empty X (empty_subset Λ)) (localize Λ f) (localize Λ g) b) :
    bare Λ J X f g ≤ 3*d + Flow.sumCost (panel L X (hl.trans hu)) (panel R X (hr.trans hu)) b := by
  let A := panel empty X (empty_subset Λ)
  let B := panel L X (hl.trans hu)
  let C := panel R X (hr.trans hu)
  have h₁ := first σ₀ hν hu hj hp (hq.trans sdiff_subset) hl hf hF hf' hg hG hg' hd ha
  have h₂ := second σ₀ hν hu hj hq hl hr hg hG hg' hb
  have h₃ := Flow.gain_le_one A (A.join B) G T (localize_cont Λ hf) (fun _ => hF _)
  have h₄ := Flow.pair B C G T A (localize_cont Λ hf) (localize_cont Λ hg) hd hc
  have h₅ := (div_le_iff₀ hd).mpr (h₂.trans_eq (sq d))
  unfold bare
  linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left h₃ hd.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
