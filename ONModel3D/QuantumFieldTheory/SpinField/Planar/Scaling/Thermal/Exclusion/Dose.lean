module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Cut

/-! Transfer from the charge filter to the ordinary sequence at a fixed
dose, as in `temperature/window.md` (3). The lattice projection is common
to the two-wall normalization, the deletion bounds and the vanishing
single-wall expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory
open NonGaussian (betaChi)
open Thermal.Ring (inner)
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {B K : ℕ}

/-- The ring law at one fixed dose. -/
def heated (v : Belt Ω B K) (T : ℕ → ℝ) (n : ℕ) (q : ℝ) : ProbabilityMeasure Ω :=
  v.law n (temperature betaChi T n q)

/-- The same wall function is evaluated before and after the change of
temperature. Only the law carries the dose. -/
def reading (v : Belt Ω B K) (a : ι → Trial Ω) (T : ℕ → ℝ) (n : ι → ℕ)
    (q : ℝ) (e : Bool) (i : ι) : ℝ :=
  (a i).read v.spin (heated v T (n i) q) e

/-- The fixed-dose assumptions. Only the magnetic pairing must have a
limit on the ordinary sequence. The two cuts may depend on the auxiliary
indices, and the error may depend on the dose. -/
structure Dose (l : Filter ι) (j : ι → ℕ) (v : Belt Ω B K) (a : ι → Trial Ω)
    (z : Cost) (T : ℕ → ℝ) (u : ℕ → ℕ) (q : ℝ) : Prop where
  converges : ∃ p, Tendsto (v.window.pairing T u q) atTop (𝓝 p)
  comparison : ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l,
    let n := u (j i)
    let b := temperature betaChi T n q
    Ring.Fits B K n → b ∈ Set.Icc (betaChi / 2) betaChi →
      ∃ P, Cut v (a i) z n b (δ i) P

variable {l : Filter ι} {j : ι → ℕ} {v : Belt Ω B K} {a : ι → Trial Ω}
  {z : Cost} {T : ℕ → ℝ} {u : ℕ → ℕ} {d q : ℝ}

/-- Fl12 and a single disappearing wall yield the `Ring.Wall` interface.
The coefficient `z.lower B d` depends on neither the dose nor the
auxiliary sequence. -/
theorem Dose.wall (h : Dose l j v a z T u q)
    (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hj : Tendsto j l atTop) (hq : 0 < q) (hc : Charged l v (u ∘ j) d a)
    (hw : ∃ e, Tendsto (reading v a T (u ∘ j) q e) l (𝓝 0)) :
    Ring.Wall l j (z.lower B d * inner B K ^ d) (v.window.pairing T u q) := by
  obtain ⟨δ, hδ, hcut⟩ := h.comparison
  let F (e : Bool) (i : ι) := z.factor * (4 * z.single) * reading v a T (u ∘ j) q e i
  refine ⟨h.converges, F false, F true, fun i => z.factor * (5 * δ i), ?_, ?_, ?_⟩
  · have hfit := (hu.comp hj).eventually (Ring.eventually_fits v.collar v.size)
    have htemp := hj.eventually (Ring.eventually_band NonGaussian.Threshold.betaChi_pos
      (hT.comp hu) q)
    filter_upwards [hc.eventually_good, hcut, hfit, htemp] with i hg hi hgeom ht
    obtain ⟨hlo, _, hhi⟩ := ht q ⟨hq.le, le_rfl⟩
    obtain ⟨P, hp⟩ := hi hgeom ⟨hlo, hhi⟩
    exact hp.compare hg
  · obtain ⟨e, he⟩ := hw
    have hF : Tendsto (F e) l (𝓝 0) := by
      simpa only [F, mul_zero] using he.const_mul (z.factor * (4 * z.single))
    cases e
    · exact Or.inl hF
    · exact Or.inr hF
  · simpa only [mul_zero] using (hδ.const_mul 5).const_mul z.factor

/-- First take the ordinary limit at each fixed dose. The common cap
follows from the same geometry and comparison constants for every dose. -/
theorem capped [l.NeBot] (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hj : Tendsto j l atTop) (hc : Charged l v (u ∘ j) d a)
    (hd : ∀ q > 0, Dose l j v a z T u q)
    (hw : ∀ q > 0, ∃ e, Tendsto (reading v a T (u ∘ j) q e) l (𝓝 0)) :
    Capped betaChi T m u :=
  v.window.capped NonGaussian.Threshold.betaChi_pos hu (hT.comp hu) hj
    (z.lower_pos v.collar d) (fun q hq => (hd q hq).wall hT hu hj hq hc (hw q hq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
