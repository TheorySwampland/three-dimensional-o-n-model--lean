module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Pairing
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! It suffices to check strong convergence of field isometries on
magnetic products of compact tests. Every square integrable field
reading is a limit of finite linear combinations of these products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical MeasureTheory Filter Stress
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (regionSpace)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

theorem strong_of_raw (L : ℕ → Radial.Ambient Q →ₗᵢ[ℝ] Radial.Ambient Q)
    (h : ∀ a : Block, a.compact →
      Tendsto (fun n => L n (raw s.regular.products a)) atTop
        (𝓝 (raw s.regular.products a))) (F : Radial.Ambient Q) :
    Tendsto (fun n => L n F) atTop (𝓝 F) := by
  have ht : F ∈ regionSpace s.regular.products Set.univ :=
    Annulus.region_ae s.regular
      (Recovery.Block.Joint.full_read (Lp.stronglyMeasurable F).measurable).aestronglyMeasurable
  have he : Equicontinuous (fun n => ⇑(L n)) :=
    fun _ => Metric.equicontinuousAt_iff.mpr fun ε hε =>
      ⟨ε,hε,fun z hz n => by rw [(L n).isometry.dist_eq,dist_comm]; exact hz⟩
  refine closure_minimal ?_ (he.isClosed_setOfPred_tendsto (l := atTop) (f := id) continuous_id) ht
  intro G hG
  change Tendsto (fun n => L n G) atTop (𝓝 G)
  induction hG using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,ha,rfl⟩ := hg
    exact h a fun i => (ha i).1
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul c x _ hx => simpa only [map_smul] using hx.const_smul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
