module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.End

/-! Finite-temperature data for both ends of the heated orbit.
The raw readings are indexed by the actual inverse temperature.
Translations of logarithmic time and changes of aperture in a single
row never change this parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (zoom)
open Equator.Window (Secant)
open Critical.Interaction (Scales)

def clock (u : ℕ → ℕ) (i : ℕ) : ℝ := Real.log (u i)

def coupling (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (i : ℕ) : ℝ :=
  temperature betaChi T (u i) q

/-- The local secant and the identification at each fixed physical
angle. Only the time labels in each bounded interval are compared.
The labels may be coupled. -/
def Contact (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (P : FieldLaw 2) (G : ℝ → ℝ)
    (f : ℕ → FieldLaw 2 → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (x y : Ω → ℝ) (R z c C : ℝ) (M : ℝ → ℝ × ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (U : ℝ → ℕ → ℝ → ℝ),
    Measurable x ∧ (∀ᵐ w ∂ρ, |x w| ≤ R ∧ |y w| ≤ R) ∧ 0 < c ∧
    (∀ β ∈ Set.Icc (betaChi / 2) betaChi, Secant (M β) (g β) z c C) ∧
    FixedAperture (reading (M ∘ coupling T q u) z (clock u)) ∧
    Average ρ x y (U ∘ coupling T q u) (g ∘ coupling T q u) (clock u) ∧
    ∀ᶠ k in atTop, TendstoLocallyUniformly
      (fun i s => U (coupling T q u i) k (clock u i + s))
      (fun s => f k (flow P G s)) atTop

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {G : ℝ → ℝ} {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {η c C B K H E r : ℝ}

theorem Contact.angular (h : Contact T q u P G (secant (quotient e) Z))
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) (hu : Tendsto u atTop atTop)
    (hp : Physical P G (quotient e) Z B K H E) (ho : Orbit P G η) :
    Angular P G (deficit (secant (quotient e) Z)) := by
  obtain ⟨Ω, mΩ, ρ, hρ, x, y, R, z, v, L, M, g, U, hx, hxy, hv, hs, hb, ha, hi⟩ := h
  have hf : ∀ᶠ i in atTop, Secant (M (coupling T q u i)) (g (coupling T q u i)) z v L :=
    (eventually_band hT hq hu).mono fun i hi => hs _ hi
  exact hp.angular ho hx hxy hf hv hb ha
    (Identifies.of_uniform (u := U ∘ coupling T q u) (t := clock u) hi)

/-- Both conclusions use the same fixed physical angle comparison.
The unrestricted endpoint conclusion is useful also for sequences of
logarithmic times going to minus infinity or alternating between ends. -/
theorem Contact.rigidity (ht : Contact T q u P G (secant (quotient e) Z))
    (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (ho : Orbit P G η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hp : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r) :
    Trace P G ∧ ∀ (s : ℕ → ℝ) (Y : FieldLaw 2), Tendsto (fun i => |s i|) atTop atTop →
      HasFieldLimit atTop (flow P G ∘ s) Y → ∃ Δ : ℝ, Scales Y Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4 := by
  have hm := ho.flow_mem hS h hT hq hz hl hg hc
  have hd := ht.angular hT hq h.strict.tendsto_atTop (hp.physical ho hS hg hc hC hm) ho
  exact ⟨hp.trace ha ho hg hc hC hS hm hd,
    fun _ _ hs hv => hp.end_scales ha ho hg hc hC hS hm hd hs hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
