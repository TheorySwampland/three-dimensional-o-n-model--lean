module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Motion
public import UniqueCFT.Entropy.WordCut
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From two slices of a tube to a motion table. Arm extension is
proved before taking real values. Straight cuts are compared only
at fixed physical lengths along the common arm realization. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path Set Filter
open scoped ENNReal Topology

variable {A : Type*} {B : Cut A ℝ≥0∞} {d : Path → Path → ℝ≥0∞}
  {q : ℝ → ℝ} {e : ℕ → ℝ → ℝ} {I : Path → ℝ} {h : ℝ}

/-- The same nonnegative residual controls extension to either side. -/
theorem cut_extension (a : B.Realizes d) (hc : B.Chain) (l p r t : Path) :
    d p r ≤ d (l ++ p) (r ++ t) := by
  obtain ⟨u, hu⟩ := a.cuts l p r
  obtain ⟨v, hv⟩ := a.cuts (l ++ p) r t
  calc
    _ ≤ d (l ++ p) r := by
      rw [hu.outer₂, hu.inner₂, hc.split u.second]
      exact le_add_of_nonneg_right zero_le
    _ ≤ _ := by
      rw [hv.outer₁, hv.inner₁, hc.split v.first]
      exact le_add_of_nonneg_right zero_le

/-- An arbitrarily small error is allowed after the two finite arms
are fixed. Neither a rate nor uniformity in the two lengths is needed. -/
def StraightBound (d : Path → Path → ℝ≥0∞) (e : ℕ → ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    (d (flats m) (flats n)).toReal ≤
      e j (4 * h * m) + e j (4 * h * n) - e j (4 * h * (m + n : ℕ)) + δ

theorem StraightBound.limit (a : StraightBound d e h) (hh : 0 < h)
    (hl : TendstoLocallyUniformlyOn e (fun x => x * q x) atTop (Ioi 0))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (d (flats m) (flats n)).toReal ≤ value q h m + value q h n - value q h (m + n) := by
  have hv (u : ℕ) (hu : 0 < u) :
      Tendsto (fun j => e j (4 * h * u)) atTop (𝓝 (value q h u)) :=
    hl.tendsto_at (show 0 < 4 * h * u by positivity)
  have ht := ((hv m hm).add (hv n hn)).sub (hv (m + n) (by omega))
  by_contra! hb
  let δ := ((d (flats m) (flats n)).toReal - (value q h m + value q h n - value q h (m+n))) / 2
  have hp : 0 < δ := half_pos (sub_pos.mpr hb)
  have hu := ge_of_tendsto (ht.add_const δ) (a m n hm hn δ hp)
  unfold δ at hu
  linarith only [hu, hb]

theorem motion_of_slices (a : B.Realizes d) (hc : B.Chain)
    (hf : ∀ p r, d p r ≠ ⊤) (hs : StraightBound d e h) (hh : 0 < h)
    (hl : TendstoLocallyUniformlyOn e (fun x => x * q x) atTop (Ioi 0))
    (hchange : LocalSteps (net (fun p r => (d p r).toReal) I))
    (hflat : ∀ n, I (flats n) = 0) :
    Motion (fun p r => (d p r).toReal) I q h := by
  refine ⟨a.mergeLaw_toReal hc hf, hchange, hflat, ?_, fun _ _ hm hn => hs.limit hh hl hm hn⟩
  intro l p r t
  rw [pulses_append, pulses_append]
  exact ENNReal.toReal_mono (hf _ _) (cut_extension a hc _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
