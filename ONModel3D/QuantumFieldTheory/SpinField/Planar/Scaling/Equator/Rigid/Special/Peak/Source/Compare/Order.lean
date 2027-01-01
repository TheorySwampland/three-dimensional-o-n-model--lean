module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Fit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep a second fixed angular window and a second fixed sensor
while changing the chord cutoff. This places the finite-scale
contact estimate before the last two approximation limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare

open Real Filter Set Metric
open Critical NonGaussian Stress.Fixed
open Final (Scene Rates series)
open Peak Peak.Curvature
open scoped Topology

variable {u : Ultrafilter ℕ} {p : ℕ → ℝ → ℝ → ℝ → ℝ}
    {m h e : ℕ → ℝ}

def Angular (u : Ultrafilter ℕ) (p : ℕ → ℝ → ℝ → ℝ → ℝ) (m h : ℕ → ℝ) :=
  ∀ η > (0:ℝ), ∀ᶠ n in (atTop : Filter ℝ), ∀ᶠ i in u,
    ∀ ε > (0:ℝ), dist (p i ε (m i) (h i)) (p i ε n (h i)) ≤ η

def Narrow (u : Ultrafilter ℕ) (p : ℕ → ℝ → ℝ → ℝ → ℝ) (h : ℕ → ℝ) :=
  ∀ᶠ n in (atTop : Filter ℝ), ∀ η > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ i in u,
    ∀ ε > (0:ℝ), dist (p i ε n (h i)) (p i ε n r) ≤ η

def Chord (u : Ultrafilter ℕ) (p : ℕ → ℝ → ℝ → ℝ → ℝ) (e : ℕ → ℝ) :=
  ∀ᶠ n in (atTop : Filter ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ η > (0:ℝ),
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in u, dist (p i (e i) n r) (p i ε n r) ≤ η

theorem replace_gate (ha : Angular u p m h) (hn : Narrow u p h) (hc : Chord u p e)
    (he : ∀ i, 0 < e i) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in u, dist (p i (e i) (m i) (h i)) (p i ε (m i) (h i)) < δ := by
  have hs : 0 < δ/6 := by positivity
  obtain ⟨n,h₁,h₂,h₃⟩ := ((ha _ hs).and (hn.and hc)).exists
  obtain ⟨r,h₄,h₅⟩ := ((h₂ _ hs).and h₃).exists
  filter_upwards [self_mem_nhdsWithin,h₅ _ hs] with ε hε h₆
  filter_upwards [h₁,h₄,h₆] with i hi hj hk
  have hu := (dist_triangle _ _ _).trans (add_le_add (hi _ (he i)) (hj _ (he i)))
  have hv := (dist_triangle _ _ _).trans (add_le_add (hi _ hε) (hj _ hε))
  exact ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans
    (add_le_add hu hk)) ((dist_comm ..).le.trans hv))).trans_lt (by linarith only [hd])

theorem order (ha : Angular u p m h) (hn : Narrow u p h) (hc : Chord u p e)
    (he : ∀ i, 0 < e i) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n in (atTop : Filter ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ i in u,
      dist (p i (e i) (m i) (h i)) (p i ε n r) < δ := by
  have hs : 0 < δ/4 := by positivity
  filter_upwards [self_mem_nhdsWithin,replace_gate ha hn hc he hs] with ε hε h₀
  filter_upwards [ha _ hs,hn] with n h₁ h₂
  filter_upwards [h₂ _ hs] with r h₃
  filter_upwards [h₀,h₁,h₃] with i hi hj hk
  exact ((dist_triangle _ _ _).trans (add_le_add hi.le ((dist_triangle _ _ _).trans
    (add_le_add (hj _ hε) (hk _ hε))))).trans_lt (by linarith only [hd])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare
end
