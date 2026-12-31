module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Target
import Mathlib.Tactic.Linarith

/-! On any sufficiently fine mesh two admissible circles straddle
the selected disk. Their distances from its boundary are between
32 and 64 mesh lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric Filter MeasureTheory
open Loop.Time
open Cell (Dilates InteriorExact ExteriorExact envelope chartRadius)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s a b i o : ℝ}

structure Pair (M : Set ℂ → VonNeumannAlgebra H) (κ : ℝ) (c : ℂ) (b a i o : ℝ) : Prop where
  target : Target M κ c b
  step : 0 < a
  small : 24*a ≤ 1
  cuts : Radius.Selected M 0 c (chartRadius κ) b i o
  left : b - i ∈ Ioo (32*a) (64*a)
  right : o - b ∈ Ioo (32*a) (64*a)

theorem Pair.room (h : Pair M κ c b a i o) : ball c o ⊆ envelope κ := by
  intro z hz
  exact mem_ball.mpr (by linarith only [dist_triangle z c 0,h.cuts.room,mem_ball.mp hz])

theorem Target.pairs [TopologicalSpace.SeparableSpace H]
    (q : Lower.Source G τ V) (hd : Dilates G) (hs : 0 < s)
    (h : Target (placed (planeNet G.net) s) κ c b) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ i o, Pair (placed (planeNet G.net) s) κ c b a i o := by
  have hp : 0 < b/64 := div_pos h.positive (by norm_num)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hp).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/64)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with a ha h₁ h₂
  change 0 < a at ha
  obtain ⟨i,hi,o,ho,hc⟩ := Radius.choose (b := b) (c := c) (p := 0) (R := chartRadius κ)
    (l := b - 64*a) (l' := b - 32*a) (u := b + 32*a) (u' := b + 64*a) q hd
    (by linarith only [h₁]) (by linarith only [ha]) (by linarith only [ha])
    (by linarith only [ha]) (by linarith only [ha])
    (by linarith only [h₂,h.room,Cell.chart_large h.ratio])
  exact ⟨i,o,h,ha,by linarith only [h₂],hc.placed hd hs,
    ⟨by linarith only [hi.2],by linarith only [hi.1]⟩,
    ⟨by linarith only [ho.1],by linarith only [ho.2]⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
end
