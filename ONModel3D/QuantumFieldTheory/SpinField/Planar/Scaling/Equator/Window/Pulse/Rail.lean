module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Realization
import Mathlib.Tactic.Positivity

/-! Finite-arm selection from ordered costs on the original physical
pulse rails. The motion table, local price and straight-strip lower
bound may be chosen after extracting the common limiting field. No
growth, short-word or periodic extension estimates are assumed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy.PulseWord Filter Set
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] {Y : ℝ → Ω} {K : Set Ω} {Z : Ω → ℝ}
  {X : ℝ → ℝ} {B C H E : ℝ} {F : ℝ → ℝ → ℝ}

/-- One uniform dyadic price constant C is enough. The bound in
the conclusion is uniform in the limiting law and the two parameters. -/
theorem lattice_of_rails (ha : Trajectory Y K) (hs : StripReading Y K X Z)
    (hx : ∀ᶠ s in atTop, 0 ≤ X s) (hb : ∀ P ∈ K, Z P ≤ B)
    (hf : ∀ᶠ s in atTop, F 0 s = 0 ∧ MonotoneOn (fun v => F v s) (Ici 0) ∧
      ConcaveOn ℝ (Ici 0) (fun v => F v s))
    (hC : 0 ≤ C)
    (hm : ∀ P ∈ K, ∀ (t : ℕ → ℝ) (q : ℝ → ℝ), Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 P) →
      TendstoLocallyUniformlyOn (fun n v => F v (t n)) (fun v => v * q v) atTop (Ioi 0) →
      ∀ h : ℝ, ∀ hh : 0 < h, h < H → ∀ ε : ℝ, ∀ hε : 0 < ε, ε < E → ∀ he : ε < 1 / 4,
      ∃ (d : Path → Path → ℝ) (I : Path → ℝ) (G : ℝ → ℝ) (a : Rail.Ledger G),
        Motion d I q h ∧ a.Original (Rail.speed hh hε he) I ∧
          (∀ r : ℤ, G (2 * 2 ^ r) ≤ C) ∧ a.Line (Z P)) :
    Lattice (fun v s => F v s / v) X (B + 1) (5 / 2 * (32 * 1536 * C)) (min H 1)
      (min E (1 / 4)) := by
  have heq : min (min E (1 / 4)) (1 / 4) = min E (1 / 4) := min_eq_left (min_le_right _ _)
  rw [← heq]
  refine lattice_of_realizations ha hs hx hb hf (by positivity) hC ?_
  intro P hP t q ht hy hq h hh hh' ε hε he
  obtain ⟨he', he''⟩ := lt_min_iff.mp he
  obtain ⟨d, I, G, a, hmotion, ho, hg, hl⟩ :=
    hm P hP t q ht hy hq h hh hh' ε hε he' he''
  exact ⟨d, I, G, hmotion, ho.expense (Rail.block_geometry _ hε he'') hε he'' hg hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
