module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Support
import Mathlib.Tactic.Linarith

/-! Existence of the localized one-sided forms from the original
mesh and the polynomial small-window estimates in its belt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Dyadic (step)
open Refined.Surface (State)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (Ordinary)
open Cap.Local (ladder Ladder)
open Belt (Paid)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {A : VonNeumannAlgebra H} {κ b i o t r s δ : ℝ} {c : ℂ}

local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]

theorem paid (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (ho : Ordinary P x G.vacuum κ) (g : Pair P κ c b δ i o) :
    Paid G.vacuum (P (ball c i)) (P (ball c b)) (P (ball c o)) := by
  obtain ⟨ι,_,_,D,f,w⟩ := fixture h hΩ hx ho g (half_pos g.step) (by linarith only [g.step])
  obtain ⟨hn,hi,hu⟩ := fixed w.mesh.toMesh w.pair w.scale w.core w.disk w.hull
  have ht := (w.mesh.ordinary.chart.mono w.mesh.chart.net w.mesh.tested.unit hΩ
    g.target.inside).indexed w.mesh.chart w.disk
  have hs := (hn.paid w.mesh.tested hi hu ht).2
  rwa [w.core.algebra_eq w.mesh.chart,w.disk.algebra_eq w.mesh.chart,w.hull.algebra_eq w.mesh.chart] at hs

theorem measured (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (ho : Ordinary P x G.vacuum κ) (g : Pair P κ c b δ i o)
    (hv : Read.Dyadic.Detects P G.vacuum) (ht : 0 < t)
    (he : Select.Aligned κ t (ball c b)) :
    (∀ r > o, Prices P G.vacuum (ring c i o) (P (ball c r)) →
      Blend.Affine (P (ball c r)) G.vacuum (innerForm P G.vacuum κ (step t) c b i o)) ∧
    (∀ r < i, Prices P G.vacuum (ring c i o) (P (ball c r)).commutant →
      Blend.Affine (P (ball c r)).commutant G.vacuum (outerForm P G.vacuum κ (step t) c b i o)) := by
  have m := h.net.placed h.scale
  obtain ⟨l,hc⟩ := ladder h g
  have hf := paid h hΩ hx ho g
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ
  have hm {R : VonNeumannAlgebra H} (hl : Room P (ring c i o) R)
      (hp : Prices P G.vacuum (ring c i o) R) :=
    affine h hΩ hx ho g (Dyadic.tends ht) hl.inside
      (fun _ hz => hl.plan hΩ hv hp ht g.target.ratio he hz)
  have h₀ := m.planar.matrix ∅ isOpen_empty Bornology.isBounded_empty
  constructor
  · intro r hr hp
    exact form_affine w l hf (m.planar.isotone (ball_subset_ball hr.le))
      (m.planar.isotone (empty_subset _)) (m.planar.locality (by simp))
      h₀ (hm (inner_room m i c hr) hp)
  intro r hr hp
  refine form_affine w (l.dual w hc) (Local.paid_opposite l.first l.last hΩ hf)
    (anti (m.planar.isotone (ball_subset_ball hr.le))) (m.planar.locality (by simp))
    ?_ h₀ (hm (outer_room m o c hr) hp)
  rw [Apart,VonNeumannAlgebra.commutant_commutant]
  exact m.planar.isotone (empty_subset _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
