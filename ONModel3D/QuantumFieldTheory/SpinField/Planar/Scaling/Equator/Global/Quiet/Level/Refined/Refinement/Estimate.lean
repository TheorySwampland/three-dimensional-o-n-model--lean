module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price for comparing adjacent meshes is proportional to
the boundary length divided by the finer mesh width. The common
valuation itself is invisible in both readings. -/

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

open Boundary (Short multiplier)
open Refined.Cell (anchor anchor_mem)
open scoped Topology

def Length (E : Set ℂ) (C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ K : Finset ℂ, Boundary.Net (frontier E) s K ∧ K.card * s ≤ C

theorem length_exists (h : Circles (frontier E)) : ∃ C : ℝ, 0 < C ∧ Length E C :=
  Short.of_circles h

variable [TopologicalSpace.SeparableSpace H] {C : ℝ}

theorem estimate (w : Seamless (planeNet G.net)) (h : Corner.Circles G) (hs : 0 < s)
    (m : Mesh (placed (planeNet G.net) s) x G.vacuum u a D f)
    (n : Mesh (placed (planeNet G.net) s) x G.vacuum u b F g)
    (hd : ∀ i, Circles (frontier (D i))) (he : ∀ j, Circles (frontier (F j)))
    (hm : Fine (tile (envelope u) D) (a/8/4)) (hn : Fine (tile (envelope u) F) (b/8/4))
    (hy : Detects (planeNet G.net) x) (hv : Detects (planeNet G.net) G.vacuum)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a)
    (hd₀ : Resolves (envelope u) D E) (he₀ : Resolves (envelope u) F E)
    (hl : Length E C) (hr : 0 ≤ r) (hc : Rates (placed (planeNet G.net) s) x G.vacuum u D a F b E r) :
    let M := placed (planeNet G.net) s
    |Reading.value M x G.vacuum u a D f E - Reading.value M x G.vacuum u b F g E| * min a b ≤
      C * multiplier 40 40 * r := by
  obtain ⟨l,h₁,h₂,h₃⟩ := actual w h hs m n hd he hm hn hy hv
  have c := joined m.chart n.chart
  have d : Extends (placed (planeNet G.net) s) (envelope u) D (Sum.elim D F) Sum.inl :=
    ⟨m.chart,c,fun _ => rfl⟩
  have e : Extends (placed (planeNet G.net) s) (envelope u) F (Sum.elim D F) Sum.inr :=
    ⟨n.chart,c,fun _ => rfl⟩
  have hp := Boundary.position d m.ratio m.step m.fine
  have hq := Boundary.position e n.ratio n.step n.fine
  obtain ⟨K,hk,hk'⟩ := hl (min a b) (lt_min m.step n.step)
    ((min_le_left ..).trans (by linarith only [m.small,m.step]))
  obtain ⟨hp',hq'⟩ := hc l h₁ h₂
  exact price _ _ _ _ hp hq ha hb hd₀.opened _
    (fun _ hi => (d.resolves hd₀).mem (anchor_mem (mem_live.mp hi))) hk hk' h₂ hr
    hp' hq' (h₃ E hd₀ he₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
