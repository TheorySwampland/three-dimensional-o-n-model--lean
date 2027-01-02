module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Compare
import Mathlib.Tactic.Linarith

/-! The polynomial estimate for normalized bounded preparations is the last ingredient needed to turn the same annular reading into a full fast test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

variable [TopologicalSpace.SeparableSpace H]

theorem stable (m : State G y s) (hr : Read.Dyadic.Regional G)
    (w : Fixture W y G.vacuum u c b δ i o a D f) (hi : W T₀ ≤ B)
    (hb : ∀ p ∈ T₀, W (ball p (2*(a/8))) ≤ B) (hx : ‖x‖ = 1) :
    Fast.StableAt B G.vacuum (Survey.form W G.vacuum u a E₀ T₀ D) x := by
  intro X C hy hp ht
  have h := Survey.stream hx hy hp ht
  have hΩ := w.mesh.tested.base.vacuum.unit
  have hd := div_pos w.mesh.step (by norm_num : (0:ℝ)<8)
  have hv := Window.detected (Reading.Detects.placed m.vacuum m.scale) T₀ hd
  have h₀ : Window.Atoms W x T₀ (a/8) := fun p hp _ _ _ hg =>
    (Passage.scaled m.net m.circles hr m.scale hg hd (h.mono (hb p hp))).finite
  have h₁ (n : ℕ) : Window.Atoms W (X n) T₀ (a/8) := fun p hp _ _ _ hg =>
    (Passage.scaled m.net m.circles hr m.scale hg hd (h.mono (hb p hp))).all n
  obtain ⟨g,hg⟩ := Window.fit w.mesh w.disk w.belt w.margin hx h₀ hv
  choose l hl using fun n => Window.fit w.mesh w.disk w.belt w.margin (hy n) (h₁ n) hv
  rw [Survey.unit hg]
  exact (fixed m hr h hΩ hi hb hg hl).congr fun n => (Survey.unit (hl n)).symm

theorem test (m : State G y s) (hr : Read.Dyadic.Regional G)
    (w : Fixture W y G.vacuum u c b δ i o a D f) (hi : W T₀ ≤ B)
    (hb : ∀ p ∈ T₀, W (ball p (2*(a/8))) ≤ B)
    (he : ∀ r : ℝ, 1 ≤ r → ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r →
      ‖Y G.vacuum‖ = 1 → ∀ g, Measurement W (Y G.vacuum) G.vacuum u a E₀ T₀ D g →
        |Window.read u a E₀ D g| ≤ C * r^31) :
    Fast.Test B G.vacuum (Survey.form W G.vacuum u a E₀ T₀ D) C 31 := by
  have hd := (Read.Dyadic.detects m.net m.circles hr).placed m.scale
  have ha := fun (x : H) (hx : Blend.Prepared B G.vacuum x) =>
    Survey.measure w hb hd (Reading.Detects.placed m.vacuum m.scale) hx
  refine ⟨Survey.affine w.trimmed hi ha,?_,fun _ => stable m hr w hi hb⟩
  intro r hr Y hy hn hx
  obtain ⟨g,hg⟩ := ha (Y G.vacuum) ⟨_,hy,rfl⟩
  rw [ray_unit hx] at hg
  rw [Survey.unit hg]
  exact he r hr Y hy hn hx g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local
end
