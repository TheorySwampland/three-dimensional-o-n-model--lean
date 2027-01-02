module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Transport

/-! An exterior path between two fixed contractions factors into
independent translations on opposite sides and one middle scaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
open QFTInfra.Foundation (radius)
open Cayley (Far)
variable {l : Spacing}
open Selection.Letter.Packet.Field
open Plane.Vertex (unit chart chamber_place remote_place inward_place outward_place
  chart_inner chart_outer chart_outside exterior_offset)
open Channel (record output exterior interiorRecord common)
open Shift (transport)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace
variable (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
    (d : Scalar.Law Q c Δ)

open Stress.Insertion.Radial (flow)
variable {m : Spacing} {q : ℝ} {w : Point 2} {p : Test Q c}
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)

theorem decompose (hu : l.val + radius u ≤ 1) (hw : m.val + radius w ≤ 1)
    (hq : q ∈ Ioc (0:ℝ) 1) (hf : Far f) (hg : Far g) (hp : Far p)
    (h : Local Δ w m.val f g)
    (h' : Local Δ u l.val (Cayley.radial d p) (Cayley.radial d (g.resize d.scales hq.1))) :
    output s false hp =
      transport s j u l unit
        (flow K₁ Δ q ((transport s j w m unit).adjoint (output s false hf))) := by
  rw [outward s j hw h hf hg,← Mode.farther s j d false hg hq,
    inward s j d hu h' hp (Cayley.farther d hg hq)]

include d in
theorem compose (hu : l.val + radius (t • axis i) ≤ 1)
    {v : ℝ} (hv : m.val + radius (v • axis i) ≤ 1)
    (hq : q ∈ Ioc (0:ℝ) 1) (hf : Far f) (hp : Far p)
    (hm : Safe f (v • axis i)) {A : Coord → Coord} (h : Maps Δ f p A)
    (he : ∀ z, localize i t l.val (invert (A z)) =
      invert (scale q (localize i v m.val z))) :
    output s false hp =
      transport s j (t • axis i) l unit
        (flow K₁ Δ q ((transport s j (v • axis i) m unit).adjoint (output s false hf))) := by
  let g := center d hm m.property
  have hg : Far g := center_far d hf hm m.property hv
  have hc : Local Δ (v • axis i) m.val f g := center_value d hm m.property
  refine decompose s j d hu hv hq hf hg hp hc ?_
  have h₁ := h.then_move (inverted d p)
  have h₂ := ((localized m.property hc).then_move (scaled d hq.1 g)).then_move (inverted d _)
  apply at_center l.property
  have ht : Maps Δ f (Cayley.radial d (g.resize d.scales hq.1))
      (localize i t l.val ∘ (invert ∘ A)) := h₂.replace fun z => (he z).symm
  refine ⟨?_,?_⟩
  · intro z y hz
    obtain ⟨w,hw,rfl⟩ := h₁.onto _ y hz
    exact ht.forward _ _ hw
  intro z y hz
  obtain ⟨w,hw,rfl⟩ := ht.onto _ y hz
  exact ⟨_,h₁.forward w y hw,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
