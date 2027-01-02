module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Half

/-! The common annular measurement agrees exactly on the two sides under the physical motion. Only the original changes of grid incur an error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Refined.Cell (tile anchor anchor_mem envelope Resolves index sheets wide)
open Refined.Valuation (edge)
open Refined.Refinement (Length restrict ignores_restrict mem_live)
open Refined.Section (Axis)
open Refined.Reading (axisCenter)
open Refined.Congruence (LevelIndex Scene Priced original straight_rule drawnAt straight Drawn)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Cap.Window (ring Fixture middle)
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {c : ℂ} {s a m b R u t C r i o δ η : ℝ} {σ : Bool}
    {K : Finset (ℂ × ℝ)}

local notation "T" => ring c i o
local notation "E" => ball c b
local notation "P" => placed (planeNet G.net) t

open UniqueCFT.Geometry.Wedge (Motion)

theorem motion {U : Motion H} (h : Actor M Ω U c b)
    (hn : Narrow b i o) (hm : 0 < m) (ha : a ≤ 2*m)
    (v : Setup M x Ω u c b δ i o a m true) (w : Setup M (U x) Ω u c b δ i o a m false) :
    v.alternate = w.alternate := by
  have hr := v.fixture
  have hr' := w.fixture
  have hg := twins hn h hr.mesh.chart hr'.mesh.chart hr.belt hr'.belt
  have hp := far hn hr.belt hr.mesh.small_tiles hm ha true
  have hp' := far hn hr'.belt hr'.mesh.small_tiles hm ha false
  obtain ⟨h₁,h₂⟩ := halves hn hr.core hr.disk hr.hull hr'.core hr'.disk hr'.hull
  have ht := (Restricted.of_tested hr.mesh.tested (index (envelope u) v.D T)).trim
  have ht' := (Restricted.of_tested hr'.mesh.tested (index (envelope u) w.D T)).trim
  have he := transfer hg h.1 ht ht' h₁ h₂ hp hp'
    (track hn hm v.rays w.rays (.inl rfl))
    (track hn hm v.rays w.rays (.inr (.inl rfl)))
    (track hn hm v.rays w.rays (.inr (.inr rfl)))
  unfold Setup.alternate
  rw [trim hn hr.core,trim hn hr'.core,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
