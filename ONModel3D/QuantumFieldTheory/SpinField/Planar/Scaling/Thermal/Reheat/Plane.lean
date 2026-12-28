module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

/-! Plane measurements on the full compact family of normalized
heated fields. Only readings at fixed positive arm length are required
to be continuous. The comparisons of repeated words use the original
physical rails of each law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Set (Ici)
open Equator.Window.Pulse
open UniqueCFT.Entropy.PulseWord (Path)
open Equator.Window (arm)

/-- Secant of the physical straight-arm cost. -/
def quotient (e : FieldLaw 2 → ℝ → ℝ) (Y : FieldLaw 2) (v : ℝ) : ℝ := e Y v / v

structure Plane (S : LatticeFamily) (e : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ)
    (B K H E : ℝ) : Prop where
  bound : 0 ≤ B
  price : 0 ≤ K
  step : 0 < H
  width : 0 < E
  strip : ∀ Y ∈ family S, Z Y ≤ B
  zero : ∀ Y ∈ family S, e Y 0 = 0
  mono : ∀ Y ∈ family S, MonotoneOn (e Y) (Ici 0)
  concave : ∀ Y ∈ family S, ConcaveOn ℝ (Ici 0) (e Y)
  continuous : ∀ n, ContinuousOn (secant (quotient e) Z n) (family S)
  rail : ∀ Y ∈ family S, ∀ h : ℝ, ∀ hh : 0 < h, h < H →
    ∀ ε : ℝ, ∀ hε : 0 < ε, ε < E → ∀ he : ε < 1 / 4,
    ∃ (d : Path → Path → ℝ) (I : Path → ℝ) (G : ℝ → ℝ) (a : Rail.Ledger G),
      Motion d I (quotient e Y) h ∧ a.Original (Rail.speed hh hε he) I ∧
        (∀ r : ℤ, G (2 * 2 ^ r) ≤ K) ∧ a.Line (Z Y)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {e : FieldLaw 2 → ℝ → ℝ}
  {Z : FieldLaw 2 → ℝ} {B K H E η c C : ℝ}

theorem Plane.order (h : Plane S e Z B K H E) (hQ : Q ∈ family S) :
    OrderedArm (quotient e Q) :=
  OrderedArm.of_concave (h.zero Q hQ) (h.mono Q hQ) (h.concave Q hQ)

theorem Plane.tables (h : Plane S e Z B K H E) (hQ : Q ∈ family S) :
    Tables (quotient e Q) (Z Q) (32 * 1536 * K) (min H 1) (min E (1 / 4)) := by
  have heq : min (min E (1 / 4)) (1 / 4) = min E (1 / 4) := min_eq_left (min_le_right _ _)
  rw [← heq]
  refine tables_of_expense (by norm_num) h.price ?_
  intro v hv hv' ε hε he
  obtain ⟨he', he''⟩ := lt_min_iff.mp he
  obtain ⟨d, I, W, a, hm, ho, hw, hl⟩ := h.rail Q hQ v hv hv' ε hε he' he''
  exact ⟨d, I, W, hm, ho.expense (Rail.block_geometry _ hε he'') hε he'' hw hl⟩

theorem Plane.physical (h : Plane S e Z B K H E) (ho : Orbit P G η)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ r, flow P G r ∈ family S) :
    Physical P G (quotient e) Z B (32 * 1536 * K) (min H 1) (min E (1 / 4)) := by
  have hK := h.price
  refine ⟨h.bound, by positivity, lt_min h.step zero_lt_one, lt_min h.width (by norm_num),
    fun s => h.strip _ (hm s), fun s => h.order (hm s), fun s => h.tables (hm s), ?_, ?_⟩
  · intro k
    let p : ↥(family S) := ⟨_, hm 0⟩
    have he : Continuous (fun t => action t p.val) :=
      (hg.joint_action ho.strict.gap hc hC hS).comp
        (f := fun t : ℝ => (p, t)) (continuous_const.prodMk continuous_id)
    have ht := (h.continuous k).comp_continuous he
      (fun t => hg.action_mem ho.strict.gap hc hC hS p.property t)
    simpa only [Function.comp_def, p, ho.action_flow, zero_add] using ht
  · exact fun s Q _ hl k => ho.test_limit hg hc hC hS hm hl (h.continuous k)

/-- All observations of the actual heated limit are taken within
the compact family, even if its original probe unit differs from
its own axial normalization. -/
theorem Orbit.flow_mem {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ}
    (ho : Orbit P G η) (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (hg : Growth η c C) (hc : 0 < c) (r : ℝ) : flow P G r ∈ family S :=
  mem_family hS h hT hq hz hl hg ho.strict.gap hc ho.strict.positive
    (s := fun _ => Real.exp r) (fun _ => Real.exp_pos _) tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
