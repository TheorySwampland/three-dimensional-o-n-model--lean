module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Fixed

/-! A surrounding box indexes the child words needed by the
corrected rules. The estimate counts only the tested sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive Approximates Tilted)
open scoped Classical Topology

variable {B U : Type} [Fintype B] {m N : ℕ}
    [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → Tilt (Word B m)} {s : ℝ} {K : ℕ → Word B m → Law B}

variable {S : Finset Site}

def inside (h : S ⊆ box N) (g : (↥S → B) → ℝ) (x : Word B N) :=
  g (fun z => x ⟨z.val,h z.property⟩)

def chart (T : Tilt (Word B m)) (s : ℝ) (J : Word B m → Law U) (b : U → B)
    (K : ℕ → Word B m → Law B) (i : ℕ) (g : Word B N → ℝ) :=
  (T.mean ∅ (response J b (frozen K g i)) s).re

variable {f : Joining.Experiment.Family (ℕ × ℕ) B ν m}
    (a : ∀ j, (f.volume t j).Readings)
    (he : f.Expands (atTop.curry atTop))
    (h : Approximates T (fun j => (f.volume t j).unweighted))
    (ht : Joining.Experiment.Priced f T s)
    (hp : ∀ᶠ n in atTop, Positive (T n) s)
    (hc : Growth.Prepared (atTop.curry atTop) (f.trial t) K)

include a he h ht hp hc in
theorem chart_limit (i : ℕ) (hS : S ⊆ box N)
    {g : (↥S → B) → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    Tendsto (fun j => sample (f.trial t j) i S g -
      chart (T j.1) s J b K i (inside hS g)) (atTop.curry atTop) (𝓝 0) := by
  let w := inside hS g
  have hw : ∀ x, |w x| ≤ 1 := fun _ => hg _
  have h₁ := frozen_sample (a := f.volume t) hc hw i
  have h₂ := fixed_limit a he h ht hp (frozen_bound (K := K) hw i)
  have h₃ : Tendsto (fun j => sample (f.trial t j) 0 (box (window m N i)) (frozen K w i) -
      chart (T j.1) s J b K i w) (atTop.curry atTop) (𝓝 0) := by
    refine Tendsto.curry (f := fun n j => sample (f.trial t (n,j)) 0
      (box (window m N i)) (frozen K w i) - chart (T n) s J b K i w) ?_
    filter_upwards [h₂] with n hn
    simpa only [chart,sub_self] using hn.sub_const (chart (T n) s J b K i w)
  have h₄ : Tendsto (fun j => sample (f.trial t j) i (box N) w -
      sample (f.trial t j) 0 (box (window m N i)) (frozen K w i))
      (atTop.curry atTop) (𝓝 0) := h₁
  have hu := h₄.add h₃
  simp only [sub_add_sub_cancel,add_zero] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
