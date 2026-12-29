module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Finite
import Mathlib.Tactic.Linarith

/-! Predict any bounded exterior observation using a finite list
of magnetic windows. The same list works against the whole inner
record, and its support stays inside the next chosen layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Scaling.Equator.Window
open Infrared Infrared.Moving
open NonGaussian
open Planar.Recovery (location)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
open Planar.Recovery.Layer (rescale rescale_fits)

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {η c C t u v w d : ℝ}

private theorem compressed (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (R : ℕ → ℕ) (ht : 1 ≤ t) (hu : t < u) (hv : u < v) (hv' : v ≤ 2) (hd : 0 < d) :
    ∃ N : ℕ, ∃ X : Fin N → Cylinder (strip v), ∀ᶠ k in atTop,
      Panel.Predicts (XY.freeState (b k)) (fun j σ => (X j).value ((z k).val • S (a k) σ))
        (layer (a k) t) (Panel.outer a R k) d := by
  let ν (k : ℕ) := XY.freeState (b k)
  let U := {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*u + 2*v}
  have hU : IsCompact U :=
    (isCompact_closedBall (0 : Point 2) (2*u + 2*v)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2))
  have hUv : U ⊆ strip v := fun _ hx =>
    ⟨by linarith only [hx.1],by linarith only [hx.2,hv]⟩
  have h₀ := half_pos hd
  obtain ⟨M,hM,hm⟩ := fits (Panel.White.thermal_step h) h.fine R ht hu (hv.le.trans hv') h₀
  obtain ⟨K,hK,hk⟩ := Panel.mass_bound h hg
  let X i := Planar.Recovery.Panel.mass (ν i) (a i)
  have hy : ∀ᶠ i : ℕ in atTop, ∃ Y : Ramp.Panel,
      (Y.support : Set Site) ⊆ location (a i) ⁻¹' U ∧
      (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 (M*K)) ∧
      Panel.Reads (ν i) (X i) Y (layer (a i) t) (Panel.outer a R i) (d/2) := by
    filter_upwards [hm,hk,Tendsto.eventually_le_const (show (0:ℝ) < 1 by norm_num) h.fine,
      Tendsto.eventually_le_const (show 0 < (v-u)/4 by linarith) h.fine] with i hi hi' ha ha'
    obtain ⟨Y,hf,hr⟩ := hi
    obtain ⟨hp,hq,hb⟩ := hi'
    refine ⟨rescale _ (X i) Y,?_,(rescale_fits hf hp hq hb).2,?_⟩
    · intro x hx
      obtain ⟨hxu,hxt⟩ := Finset.mem_sdiff.mp (hf.1 hx)
      exact ⟨by linarith only [lower ht hxt,ht,ha],
        by linarith only [upper (ht.trans hu.le) (hv.le.trans hv') hxu,ha']⟩
    · unfold Panel.Reads
      have hX : 0 < X i := hq
      simp only [Panel.rescale_vector hX]
      exact hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 hy
  choose Y hY using fun i => hN (max N i) (le_max_left _ _)
  let Tests (i : ℕ) (F : Ω → ℝ) := ∃ q : Gaussian.Table (Coord (Y i)) → ℝ,
    Test q 1 ∧ F = Gaussian.smooth q ∘ vector (X i) (Y i)
  have hn : Moving.Noisy ν (strip v) a (fun _ => Set.univ) Tests := by
    intro ε hε
    refine ⟨U,M*K,hU,hUv,mul_pos hM hK,?_⟩
    filter_upwards [eventually_ge_atTop N] with i hi
    have hh := hY i
    rw [max_eq_right hi] at hh
    refine ⟨Y i,hh.1,hh.2.1,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact Panel.exact_panel (Y i) (a i) (ν i) q hq hε
  have ho : IsOpen (strip v) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨m,V,hV⟩ := Smooth.realization hS h hg hη hc hC ho _ _ hn _ h₀
  refine ⟨m,V,?_⟩
  filter_upwards [hV,eventually_ge_atTop N] with i hV' hi
  have hh := hY i
  rw [max_eq_right hi] at hh
  refine Panel.transfer hh.2.2 (fun j => ?_) (fun q hq => hV' _ ⟨q,hq,rfl⟩)
  refine ⟨(V j).read.continuous.measurable.comp (Measurable.of_eval fun k => ?_),
    fun _ => (V j).bound _⟩
  exact (continuous_eval_const ((V j).test k)).measurable.comp
    (lattice_scaled hS (fun _ => z i) (a i)).1

theorem menu (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (R : ℕ → ℕ) (ht : 1 ≤ t) (htw : t < w) (hw : w ≤ 2) (hd : 0 < d) :
    ∃ N : ℕ, ∃ X : Fin N → Cell annulus, ∀ᶠ k in atTop,
      let W := fun j => ⇑(sample hS (a k) (z k) (X j).row)
      Panel.Predicts (XY.freeState (b k)) W (layer (a k) t) (Panel.outer a R k) d ∧
      ∀ j, DependsOn (W j) (layer (a k) w : Set Site) := by
  obtain ⟨u,hu,hu'⟩ := exists_between htw
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  have hv₂ := hv'.le.trans hw
  obtain ⟨N,Y,hy⟩ := compressed hS h hg hη hc hC R ht hu hv hv₂ hd
  choose X hx using fun j => (Y j).encode
  refine ⟨N,fun j => extend hv₂ (X j),?_⟩
  filter_upwards [hy,Tendsto.eventually_le_const (show 0 < 4*(w-v) by linarith) h.fine]
    with i hi ha
  refine ⟨?_,fun j => sampled hS (z i) (X j) (ht.trans htw.le) ha⟩
  change Panel.Predicts _ (fun j σ => (X j).row.apply
    (Real.sqrt 2 • ((z i).val • S (a i) σ))) _ _ _
  simpa only [hx] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
