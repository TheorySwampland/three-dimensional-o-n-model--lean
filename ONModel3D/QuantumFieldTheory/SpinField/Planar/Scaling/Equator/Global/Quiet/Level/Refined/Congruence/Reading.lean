module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Sleeve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Compare
import Mathlib.Tactic.Linarith

/-! Read the exterior correction and the restricted half edge on
an arbitrary partition resolving the double cap and its window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Loop.Time
open Refined.Cell (envelope index algebra tile anchor Resolves sheets wide)
open Refined.Reading (Inside Mesh)
open Refined.Valuation (edge)
open Refined.Refinement (restrict)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {M : Set ℂ → VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {x Ω : H} {u a ε : ℝ} {A E : Set ℂ} {z : ℝ × ℝ}
    {f : Finset (Finset ι) → ℝ}

def constant (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (A E : Set ℂ) :=
  fixed x Ω (M ∅) (M E) (M (A \ closure E)) (M A)

theorem ExactWindow.frame (h : ExactWindow M u A E) (hc : Cell.Chart M (envelope u) D)
    (ha : Resolves (envelope u) D A) (he : Resolves (envelope u) D E) (hi : E ⊆ A) :
    Frame (algebra M (envelope u) D) (index (envelope u) D E) (index (envelope u) D A) := by
  refine ⟨Cell.index_mono hi,he.exact hc h.inside,ha.exact_compl hc h.outside,?_⟩
  rw [← Cell.index_sdiff he]
  exact (ha.sdiff he).exact_compl hc h.annulus

theorem far (m : Mesh M x Ω u a D f) (ha : Resolves (envelope u) D A)
    (he : Resolves (envelope u) D E) (hA : ball 0 (5/2) ⊆ A) (hE : E ⊆ ball 0 2)
    (hs : 32*a ≤ 1) :
    Parity.Far (wide u a D) (sheets u a D) (index (envelope u) D A)ᶜ (index (envelope u) D E) := by
  refine Cell.far_of_anchors m.ratio m.step m.fine ?_
  intro i hi j hj
  have hv := mem_ball.mp (hE (Cell.anchor_inside he hj))
  have hu : 5/2 ≤ dist (anchor (tile (envelope u) D) i) 0 := by
    by_cases ht : (tile (envelope u) D i).Nonempty
    · exact le_of_not_gt fun hl => ha.miss (Finset.mem_compl.mp hi) (Cell.anchor_mem ht)
        (subset_closure (hA (mem_ball.mpr hl)))
    rw [Cell.anchor_empty ht]
    norm_num
  linarith only [hs,hu,hv,dist_triangle (anchor (tile (envelope u) D) i)
    (anchor (tile (envelope u) D) j) 0]

variable [TopologicalSpace.SeparableSpace H]

theorem ExactWindow.value (h : ExactWindow M u A E) (m : Mesh M x Ω u a D f)
    (ha : Resolves (envelope u) D A) (he : Resolves (envelope u) D E)
    (hA : ball 0 (5/2) ⊆ A) (hE : E ⊆ ball 0 2) (hs : 32*a ≤ 1)
    (hw : Inside M A x Ω E) :
    Reading.value M x Ω u a D f E = constant M x Ω A E +
      Cap.Window.read u a E D (restrict (index (envelope u) D A) f) := by
  have hi : E ⊆ A := hE.trans ((ball_subset_ball (by norm_num : (2:ℝ) ≤ 5/2)).trans hA)
  have hp : ∀ i j, (sheets u a D).separated i j → wide u a D i j :=
    fun _ _ => Cell.grid_far m.step (by linarith only [m.step]) m.fine
  have hr := (h.frame m.chart ha he hi).reduce m.tested hp (far m ha he hA hE hs)
    (by rw [ha.algebra_eq m.chart,he.algebra_eq m.chart]; exact hw.1)
    (by rw [ha.algebra_eq m.chart,he.algebra_eq m.chart]; exact hw.2)
  have h₀ : algebra M (envelope u) D ∅ = M ∅ := by simp [algebra,Cell.pack]
  rw [← Cell.index_sdiff he,(ha.sdiff he).algebra_eq m.chart,ha.algebra_eq m.chart,
    he.algebra_eq m.chart,h₀] at hr
  exact hr

theorem inside (q : Lower.Source G τ V) (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hx : ‖x‖ = 1) (hv : ‖G.vacuum‖ = 1)
    (h : Strong.Estimates x (planeNet G.net) 48 (1/200) ε) (hz : z ∈ Loop.patch)
    (hA : ball 0 (5/2) ⊆ A) (hE : E ⊆ ball 0 2) :
    Inside (Table.net G z) A x G.vacuum E := by
  have hm := (Seamless.placed (M := planeNet G.net) ⟨q.planar,q.circles⟩ (orbit_pos hz)).planar
  obtain ⟨hl,hr⟩ := Reading.placed_info (r := 2) (R := 5/2) q hf hx h hz two_pos le_rfl (by norm_num)
  have hh : Apart (Table.net G z (ball 0 (5/2))).commutant (Table.net G z (ball 0 2)) :=
    anti (hm.isotone (ball_subset_ball (by norm_num)))
  exact ⟨(hl.swap hx hh.symm).mono hx (anti (hm.isotone hA)) (hm.isotone hE),
    (hr.swap hv hh.symm).mono hv (anti (hm.isotone hA)) (hm.isotone hE)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
