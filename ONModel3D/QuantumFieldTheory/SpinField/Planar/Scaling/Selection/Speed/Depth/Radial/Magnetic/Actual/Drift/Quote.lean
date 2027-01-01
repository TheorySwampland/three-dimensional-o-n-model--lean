module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Test
import Mathlib.Tactic.Linarith

/-! Take one truncation meeting both the centered remainder
estimate and the translation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z : ℕ → Letters A} (h : Linked l w m K u κ D p (Chain.Scale.Report.layers Z))


open Window
open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "α" => size D p (layers Z) w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


open Residual (unitScale)
open Translate (place)
local notation "τ" => StatisticalMechanics.move

variable {B : ℕ} {L M : ℕ → ℕ} {v : ℕ → Site} {f : ∀ s, Reverse.Test A (L s)}
    (i : Position l (size D p (layers Z) w m)) (hs : Sight l (size D p (layers Z) w m) B L M v f)

local notation "j" => fun s => move (i.val s) s
local notation "y" => fun s => gap D p (layers Z) s 0
local notation "gapᵢ" => fun s => gap D p (layers Z) s (i.val s)
local notation "U" => measured_rows G


set_option maxHeartbeats 1600000 in
theorem quote (ha : Ray.Aligned g (layers Z) b D e G)
    (he : Row.Estimates l α U (gap D p (layers Z)) h.change)
    (hd : Fixed l α D p (layers Z) G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hc : J ≤ fun s => (Integrability.cap S s:ℝ)) (n : ℕ) :
    ∃ k ≥ n, (fun s => evaluate (M s) (hs.view s) (h.change s (i.val s)) -
      jet (functional U j M hs.view) k gapᵢ s) =O[l] rate α (n+1/2) := by
  obtain ⟨hh,ht⟩ := hd i
  obtain ⟨H,hH⟩ := hs.units h.positive
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht (n+1))
  obtain ⟨k,hk,hq⟩ := quote_test h.positive he i hs.slow hs.test (max n r)
  have hn : n ≤ k := (le_max_left ..).trans hk
  have hv := hr k ((le_max_right ..).trans hk) H
  have hu := (Ray.shift hw hJ hl h i).eventually
    ((eventually_all_finset (Finset.range k)).mpr fun d _ => (ha.priced.unit d).and (ha.graded d))
  have hw' := covered h i hs hw hJ hl hc
  have h₀ : (fun s => jet (functional U j L f) k gapᵢ s - jet (functional U j M hs.view) k gapᵢ s)
      =O[l] fun s => α s^(n+1) := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hv,hu,hw',hH,hs.test] with s hv hu hM hH hf
    have hg := fun d hd => hu d (Finset.mem_range.mpr hd)
    have hL := (hs.width s).trans hM
    rw [Real.norm_eq_abs,abs_sub_comm,applied i s k hM hg,applied i s k hL hg,
      Sight.view,Translate.lift_place,← zero_place hL]
    exact hv _ hH.1 _ hH.2 _ _ _ hf
  refine ⟨k,hn,?_⟩
  have ha' := hq.trans (rate_mono h.positive (show (n:ℝ)+1/2 ≤ ((max n r:ℕ):ℝ)+1/2 from
    add_le_add (Nat.cast_le.mpr (le_max_left ..)) le_rfl))
  have hb := h₀.trans ((rate_power h.positive (n+1)).trans (rate_mono h.positive
    (show (n:ℝ)+1/2 ≤ ((n+1:ℕ):ℝ) by push_cast; linarith)))
  refine (ha'.add hb).congr' ?_ EventuallyEq.rfl
  filter_upwards [hh] with s hh
  rw [sub_add_sub_cancel,homogeneous h i hs hh.1 hh.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
