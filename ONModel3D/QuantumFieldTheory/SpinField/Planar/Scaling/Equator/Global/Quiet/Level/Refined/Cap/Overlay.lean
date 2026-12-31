module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Surface.Overlay
import Mathlib.Tactic.Linarith

/-! Extra circular windows may be inserted before constructing the common
primitive. We choose one that ignores all empty atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric Filter
open Refined.Cell (envelope tile Fine Resolves)
open Refined.Reading (Mesh Detects value Ordinary overlay Labels)
open Refined.Transverse (Circles)
open Refined.Section (Radials)
open Refined.Surface (Sample State)
open Refined.Refinement (Extends Ignores live)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {x Ω : H}
    {E : Set ℂ} {κ a s : ℝ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ}

structure Partition (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) : Prop extends Mesh M x Ω κ a D f where
  circles : ∀ i, Circles (frontier (D i))
  radial : Radials (envelope κ) D a
  small_tiles : Fine (tile (envelope κ) D) (a/8/4)
  supported : Ignores (live (envelope κ) D) f

theorem Partition.sample (m : Partition M x Ω κ a D f) (hd : Resolves (envelope κ) D E) :
    Sample M x Ω κ a E (Reading.value M x Ω κ a D f E) :=
  ⟨ι,inferInstance,inferInstance,D,f,m.toMesh,m.circles,m.radial,m.small_tiles,hd,rfl⟩

variable [TopologicalSpace.SeparableSpace H]
local notation "P" => placed (planeNet G.net) s

theorem build (h : State G x s) (hΩ : ‖G.vacuum‖ = 1)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ)
    (ha : 0 < a) (hb : 24*a ≤ 1) (c : Cell.Chart P (envelope κ) D)
    (hd : ∀ i, Circles (frontier (D i))) :
    ∃ K : Finset ℂ, ∃ g : Finset (Finset (Labels 1 a K ⊕ ι)) → ℝ,
      Partition P x G.vacuum κ a (Sum.elim (overlay 1 κ a K) D) g := by
  obtain ⟨K,hK⟩ := Reading.covers κ ha
  have hb' := Reading.chart c.net 1 hk ha K
  let L := Sum.elim (overlay 1 κ a K) D
  have d : Extends P (envelope κ) (overlay 1 κ a K) L Sum.inl :=
    ⟨hb',Refinement.joined hb' c,fun _ => rfl⟩
  have hg := Refinement.combined (Reading.overlay_circles 1 hk ha K) hd
  have hr := Cell.chart_pos hk
  have hm := d.fine.actual hΩ ⟨0,mem_ball_self hr⟩ h.scale h.net h.circles
  have hf := d.finer (hK.fine 1 hk)
  obtain ⟨g,ht,hi⟩ := Refinement.common d.fine hm (Circles.ball 0 hr)
    hg (by linarith only [ha] : 0 < a/8) hf hx (Detects.placed h.actual h.scale) (Detects.placed h.vacuum h.scale)
  exact ⟨K,g,⟨⟨d.fine,hk,ha,hb,d.finer (hK.coarse 1 hk ha),ht,ho⟩,hg,
    fun z hz k => d.resolves (Section.radial hb' hk ha z hz k),hf,hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
