module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Signed

/-! Combine the two-slice chain rule and the one-sided finite detector.
All signed corrections are computed from ordered rail costs. The
rectangle readings need only approach the target along arbitrarily
large depths and can be drawn from a different finite family at each
new depth. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path Filter Set
open scoped Topology ENNReal

universe u

variable {Ω : Type*} [TopologicalSpace Ω] {Y : ℝ → Ω} {K : Set Ω} {Z : Ω → ℝ}
  {X : ℝ → ℝ} {B C H E : ℝ} {F : ℝ → ℝ → ℝ}

/-- The two local identities and the straight cut comparison are
required only after taking the common field and positive-arm limits.
The straight comparison itself uses the original finite arms. -/
theorem lattice_of_slices (ha : Trajectory Y K) (hs : StripReading Y K X Z)
    (hx : ∀ᶠ s in atTop, 0 ≤ X s) (hb : ∀ P ∈ K, Z P ≤ B)
    (hf : ∀ᶠ s in atTop, F 0 s = 0 ∧ MonotoneOn (fun v => F v s) (Ici 0) ∧
      ConcaveOn ℝ (Ici 0) (fun v => F v s))
    (hC : 0 ≤ C)
    (hm : ∀ P ∈ K, ∀ (t : ℕ → ℝ) (q : ℝ → ℝ), Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 P) →
      TendstoLocallyUniformlyOn (fun j v => F v (t j)) (fun v => v * q v) atTop (Ioi 0) →
      ∃ (Q : ℝ → ℝ → ℝ → Prop) (ρ C₀ : ℝ), ρ < 1 ∧ Line.Copies Q C₀ ρ ∧
        (Z P : EReal) ≤ limsup (Line.rate Q) atTop ∧
        ∀ h : ℝ, ∀ hh : 0 < h, h < H → ∀ ε : ℝ, ∀ hε : 0 < ε, ε < E → ∀ he : ε < 1 / 4,
        ∃ (G : ℝ → ℝ) (a : Rail.Ledger G) (A : Type u) (b : Cut A ℝ≥0∞)
          (d : Path → Path → ℝ≥0∞), (∀ r : ℤ, G (2 * 2 ^ r) ≤ C) ∧ Line.Detector Q a ρ ∧
          b.Realizes d ∧ b.Chain ∧ (∀ p v, d p v ≠ ⊤) ∧
          StraightBound d (fun j v => F v (t j)) h ∧
          LocalSteps (net (fun p v => (d p v).toReal) (a.correction (Rail.speed hh hε he)))) :
    Lattice (fun v s => F v s / v) X (B + 1) (5 / 2 * (32 * 1536 * C)) (min H 1)
      (min E (1 / 4)) := by
  refine lattice_of_rails ha hs hx hb hf hC ?_
  intro P hP t q ht hy hq h hh hh' ε hε hε' he
  obtain ⟨Q, ρ, C₀, hρ, hc, hr, hT⟩ := hm P hP t q ht hy hq
  obtain ⟨G, a, A, b, d, hg, hd, hu, hchain, hfin, hbound, hlocal⟩ :=
    hT h hh hh' ε hε hε' he
  let s := Rail.speed hh hε he
  exact ⟨fun p v => (d p v).toReal, a.correction s, G, a,
    motion_of_slices hu hchain hfin hbound hh hq hlocal (a.correction_flat s),
    a.original s, hg, hd.line hρ hc hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
