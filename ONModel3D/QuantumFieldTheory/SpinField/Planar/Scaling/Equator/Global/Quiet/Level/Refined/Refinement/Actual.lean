module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Mesh
import Mathlib.Tactic.Linarith

/-! A valuation on the combined partition compares any two
readings on the same physical chart. The comparison uses
finiteness on transverse cuts at the smaller of the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

open Set Metric
open Refined.Cell (tile tile_mem border code code_mem pack pack_tiles algebra index Resolves)
open Refined.Parity (Tested)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {A E : Set ℂ} {D : ι → Set ℂ} {F : κ → Set ℂ} {j : ι → κ} {z : ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (Detects Mesh value)
open Refined.Cell (envelope sheets Fine wide)
open Refined.Transverse (Circles)
open Refined.Valuation (Grid edge)

variable {G : Ground H} {s a b u r : ℝ} {x Ω : H}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem combined (h : ∀ i, Circles (frontier (D i))) (k : ∀ j, Circles (frontier (F j))) :
    ∀ l, Circles (frontier (Sum.elim D F l)) := by
  rintro (i|j)
  · exact h i
  exact k j

theorem compatible (m : Mesh M x Ω u a D f) :
    ∀ i k, (sheets u a D).separated i k → wide u a D i k :=
  fun _ _ => Cell.grid_far m.step (by linarith only [m.step]) m.fine

variable [TopologicalSpace.SeparableSpace H]

theorem common (c : Cell.Chart M A D) (h : Parity.Bounded (algebra M A D) Ω)
    (hc : Circles (frontier A)) (hd : ∀ i, Circles (frontier (D i)))
    (hr : 0 < r) (hf : Fine (tile A D) (r/4)) (hx : ‖x‖ = 1)
    (u : Detects M x) (v : Detects M Ω) :
    ∃ g, Tested (algebra M A D) x Ω (Cell.apart (tile A D) (3*r)) g ∧ Ignores (live A D) g := by
  have hh : Fine (tile A D) r := fun i z hz w hw =>
    (hf i z hz w hw).trans (by linarith only [hr])
  obtain ⟨f,t⟩ := Parity.exists_tested h (hh.separation hr) hx
    (Transverse.finite_of_geometry c hc hd hr hf hx (u hr))
    (Transverse.finite_of_geometry c hc hd hr hf h.vacuum.unit (v hr))
  exact ⟨_,(live_algebra M A D).tested t,ignores_restrict _ _⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem joined_fine {s t : ℝ} (c : Cell.Chart M A D) (d : Cell.Chart M A F)
    (h : Fine (tile A D) (s/4)) (k : Fine (tile A F) (t/4)) :
    Fine (tile A (Sum.elim D F)) (min s t / 4) := by
  rcases le_total s t with hl|hl
  · rw [min_eq_left hl]
    exact (show Extends M A D (Sum.elim D F) Sum.inl from
      ⟨c,joined c d,fun _ => rfl⟩).finer h
  rw [min_eq_right hl]
  exact (show Extends M A F (Sum.elim D F) Sum.inr from
    ⟨d,joined c d,fun _ => rfl⟩).finer k

theorem actual (w : Seamless (planeNet G.net)) (h : Corner.Circles G) (hs : 0 < s)
    (m : Mesh (placed (planeNet G.net) s) x G.vacuum u a D f)
    (n : Mesh (placed (planeNet G.net) s) x G.vacuum u b F g)
    (hd : ∀ i, Circles (frontier (D i))) (he : ∀ j, Circles (frontier (F j)))
    (hm : Fine (tile (envelope u) D) (a/8/4)) (hn : Fine (tile (envelope u) F) (b/8/4))
    (hy : Detects (planeNet G.net) x) (hv : Detects (planeNet G.net) G.vacuum) :
    let M := placed (planeNet G.net) s
    let A := envelope u
    let B := Sum.elim D F
    let P := lift (sheets u a D) (forget (Sum.inl : ι → ι ⊕ κ))
    let Q := lift (sheets u b F) (forget (Sum.inr : κ → ι ⊕ κ))
    ∃ l, Tested (algebra M A B) x G.vacuum (Cell.apart (tile A B) (3*min (a/8) (b/8))) l ∧
      Ignores (live A B) l ∧ ∀ E, Resolves A D E → Resolves A F E →
        2 * (Reading.value M x G.vacuum u a D f E - Reading.value M x G.vacuum u b F g E) =
          edge (Q.project (P.energy l)) (index A B E) - edge (P.project (Q.energy l)) (index A B E) := by
  have c := joined m.chart n.chart
  have hr := Cell.chart_pos m.ratio
  have hb := c.actual m.tested.base.vacuum.unit ⟨0,mem_ball_self hr⟩ hs w h
  have hc := combined hd he
  have hp : 0 < min (a/8) (b/8) := lt_min (by linarith only [m.step]) (by linarith only [n.step])
  obtain ⟨l,hl,ht⟩ := common c hb (Circles.ball 0 hr) hc hp
    (joined_fine m.chart n.chart hm hn) m.tested.unit (hy.placed hs) (hv.placed hs)
  refine ⟨l,hl,ht,?_⟩
  intro E d e
  have h₁ : Extends (placed (planeNet G.net) s) (envelope u) D (Sum.elim D F) Sum.inl := ⟨m.chart,c,fun _ => rfl⟩
  have h₂ : Extends (placed (planeNet G.net) s) (envelope u) F (Sum.elim D F) Sum.inr := ⟨n.chart,c,fun _ => rfl⟩
  exact compare h₁ h₂ m.tested n.tested hl ht
    (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
    (compatible m) (compatible n) d e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
