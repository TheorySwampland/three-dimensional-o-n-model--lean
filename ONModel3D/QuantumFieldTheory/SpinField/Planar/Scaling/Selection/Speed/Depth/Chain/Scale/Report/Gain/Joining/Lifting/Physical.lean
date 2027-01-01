module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Mode

/-! The gradient criterion is used only at the physical law. An
actual cluster and its exterior probes are available at this point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

variable {f : Frame (base v) F} {V : Hilbert v.q} {z : F} {o : Observation v d w}

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem detected (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (h : f.Permanent)
    (hs : ∀ z, f.seed z ∈ symmetricSubspace v) (hg : Eigen f) :
    f.Detected := by
  intro z hz V hv hzero
  obtain ⟨d,hd,w,hw,o,r,hr,ho,ha⟩ := hg z hz
  have hl := Selection.Letter.Packet.Field.Low.lowest (v := v) hν hS hp hQ hd hw
  obtain ⟨X,hX,hx,h₀⟩ := series_zero h hs hl ho ha hv
  obtain ⟨Y,hY,hy⟩ := hs z
  change Y.val = f.seed z at hy
  have h₁ : o.read Y = r z := by
    obtain ⟨Y',hY',h₁⟩ := ho z
    rw [show Y = Y' from Subtype.ext (hy.trans hY'.symm)]
    exact h₁
  have ht : (X+Y).val = V := by rw [Submodule.coe_add,hx,hy,sub_add_cancel]
  obtain ⟨c,hc,D,hf⟩ := h.smooth z hv
  change Carrier.gradient v.homogeneous (canon (Contact.model_positive v) V) 0 = 0 at hzero
  rw [← ht] at hf hzero
  have hu := Contact.model_gradient v (x := X+Y) hc hf hzero
  have hm := Selection.Letter.Packet.Low.reading_zero hν hS hp hQ he hd hw o
    ((v.U.Sym v.fixed).add_mem hX hY) hu
  rw [map_add,h₀,zero_add,h₁] at hm
  exact hr hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
