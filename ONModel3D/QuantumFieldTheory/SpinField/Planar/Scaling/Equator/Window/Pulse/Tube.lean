module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Lower

/-! Finite-arm selection using sampled lattice disks, tubes and strips.
The strip reading on a realization is proved from finite rectangles.
The magnetic rate need not have been identified with a strip limit,
and no upper bound on that rate is needed as input. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path Filter Real Set
open scoped Topology ENNReal

universe u

variable {Ω : Type*} [TopologicalSpace Ω] {Y : ℝ → Ω} {K : Set Ω}
  {S : Finset Site → ℝ} {b C d A H E : ℝ}
  {Q : Ω → ℝ → ℝ → ℝ → ℝ → Prop} {Z : Ω → ℝ → ℝ} {ρ : Ω → ℝ}

/-- Only finite physical rectangles at strictly positive margins
are compared with the magnetic readings of a cluster law. -/
theorem strip_reading (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C)
    (hq : ∀ P ∈ K, Magnetic (Q P) (Z P) (ρ P))
    (hr : ∀ P ∈ K, ∀ t : ℕ → ℝ, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      Lower S (Q P) (exp ∘ t) ∧ Upper S (Z P) (exp ∘ t)) :
    StripReading Y K (reading S) (fun P => Z P 2) := by
  intro P hP t ht hy
  obtain ⟨hl, hu⟩ := hr P hP t ht hy
  exact (hq P hP).limit hs he hp hc hm hC (tendsto_exp_atTop.comp ht) hl hu

theorem rate_bound (ha : Trajectory Y K) (hs : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d)
    (hr : StripReading Y K (reading S) (fun P => Z P 2)) :
    ∀ P ∈ K, Z P 2 ≤ C / 2 := by
  intro P hP
  obtain ⟨t, ht, hy⟩ := (ha.mem P).mp hP
  exact le_of_tendsto (hr P hP t ht hy) (ht.eventually (bound hs he hp))

/-- All strip quantities and original arm contacts are computed
from the same entropy S on the sampled lattice. Only fixed lengths
are tested in the comparison with the two physical slices. -/
theorem lattice (ha : Trajectory Y K) (hs : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hq : ∀ P ∈ K, Magnetic (Q P) (Z P) (ρ P))
    (hr : ∀ P ∈ K, ∀ t : ℕ → ℝ, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      Lower S (Q P) (exp ∘ t) ∧ Upper S (Z P) (exp ∘ t))
    (htube : ∀ P ∈ K, ∀ (t : ℕ → ℝ) (q : ℝ → ℝ), Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 P) →
      TendstoLocallyUniformlyOn (fun j v => arm S v (t j)) (fun v => v * q v) atTop (Ioi 0) →
      ∀ h : ℝ, ∀ hh : 0 < h, h < H → ∀ ε : ℝ, ∀ hε : 0 < ε, ε < E → ∀ hsmall : ε < 1 / 4,
      ∃ (G : ℝ → ℝ) (a : Rail.Ledger G) (α : Type u) (f : Cut α ℝ≥0∞)
        (r : Path → Path → ℝ≥0∞), (∀ l : ℤ, G (2 * 2 ^ l) ≤ A) ∧
        Line.Detector (Q P 2) a (ρ P) ∧ f.Realizes r ∧ f.Chain ∧
        (∀ p v, r p v ≠ ⊤) ∧ Contact S t r h ∧
        LocalSteps (net (fun p v => (r p v).toReal) (a.correction (Rail.speed hh hε hsmall)))) :
    Lattice (fun v s => arm S v s / v) (reading S) (C / 2 + 1)
      (5 / 2 * (32 * 1536 * A)) (min H 1) (min E (1 / 4)) := by
  have hread := strip_reading hs he hp hc hm hC hq hr
  refine lattice_of_slices ha hread (Eventually.of_forall (nonneg hs he))
    (rate_bound ha hs he hp hread) ?_ hA ?_
  · exact Eventually.of_forall fun s =>
      ⟨by simp [arm], arm_mono hs s, arm_concave hs s⟩
  intro P hP t q ht hy hlim
  obtain ⟨C₀, hcopy⟩ := (hq P hP).copies _ two_pos
  refine ⟨Q P 2, ρ P, C₀, (hq P hP).power, hcopy, (hq P hP).sample _ two_pos, ?_⟩
  intro h hh hh' ε hε hε' hsmall
  obtain ⟨G, a, α, f, r, hg, hdet, hreal, hchain, hfin, hcontact, hloc⟩ :=
    htube P hP t q ht hy hlim h hh hh' ε hε hε' hsmall
  exact ⟨G, a, α, f, r, hg, hdet, hreal, hchain, hfin, hcontact.straight hs hh, hloc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
