module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Powers
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Physical

/-! The modular conjugation of each disk acts on the whole physical
plane by inversion. Magnetic powers give the action on a wedge. The
separating frames identify its magnetic part, and the local charge
argument gives the action on all operators of an open region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical Critical.Interaction Filter MeasureTheory Metric NonGaussian
open Equator.Loop.Time
open Rigid.Special.Axis
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (stabilizer mem_stabilizer ambient)
open Planar.Recovery.Plane.Embedding (j)
open Thermal.Dose.Transport.Physical (inversion scaling disc_disk)
open Selection.Speed (spacing)
open UniqueCFT.Geometry.Wedge (Point conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

/-- Every circle on a physical grid of a conformal law reflects the net. -/
theorem circles (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Circles G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  obtain ⟨V,hV⟩ := Dilation.physical_space hν hS ha hl hn hu hW ht he K
  obtain ⟨h,-⟩ := Dilation.physical_dilates hν hS ha hl hn hu hW ht he K hD hY
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have cd := concentric r hν hS ha hl hn hu hW ht he K hV h
  have hd := disc_disk hν hS ha hl hn hu hW ht he
  have ce := centred_of_concentric hV h cd hd
  refine circles_of_invert hV h ((g.plane isOpen_ball).trans (hd 1)) ?_ ?_
  · intro b A ho
    have hb : IsOpen ((fun z : ℂ => Real.exp b • z) '' A) :=
      (Homeomorph.smulOfNeZero (Real.exp b) (Real.exp_ne_zero b)).isOpenMap A ho
    have hN {B : Set ℂ} (hB : IsOpen B) : planeNet G.net B = localNet hν (nested_le U hW) (ht.mono_left hu) B := g.plane hB
    rw [hN ho,hN hb]
    exact cd.dilate b A ho
  obtain ⟨M,Y,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  obtain ⟨D,I,heq,⟨K₀⟩,hL,hT,-⟩ :=
    MagneticNet.on_physical r hν hS ha hl hu hW ht he hp hM hr had hA hw
  have ht₀ : Turns A I (inversion h) (scaling h) := by
    refine turns_of_mirrors (Δ := Δ) fun {s} hs' {v w} hv => ?_
    rw [← mirror_radius hV h hs']
    exact Disk.physical_mirrors hν hS hp hP hs ha hl hn hu hW ht he K hD hY hM D hA hw hL hT hs' hv
  let N := localNet hν (nested_le U hW) (ht.mono_left hu)
  let J := j r hν hS ha hl hn hu (nested_le U hW) ht he
  let U₀ := stabilizer N J
  have hamb := ambient hν hS ha hl hn hu hW ht he
  have m := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have f := Lower.Frame.physical r hν hS ha hl hn hu hW ht he hp
  have hf (y : Hilbert hν (nested_le U hW) (ht.mono_left hu)) :
      (∀ u : U₀, u.val y = y) ↔ y ∈ Set.range I := by
    rw [heq]
    exact m.fixed_iff hamb f y
  have hm (u : U₀) (B : Set ℂ) (ho : IsOpen B) : conjugate u.val (N B) = N B :=
    (mem_stabilizer.mp u.property).2 B ho
  have hfield (u : U₀) (O : Set Point) (ho : IsOpen O) :
      conjugate u.val (G.net.alg O) ≤ G.net.alg O :=
    ((MagneticNet.Null.grid_spatial_symmetry g u.val (m.fixed u.property) (hm u)
      (Light.Symmetry.parallel r hν hS ha hl hn hu hW ht he m u)).2 O ho).le
  have hsep := separates hL K₀ ht₀ ce hf hfield
  exact fun _ ho hz => invert r hν hS ha hl hn hu hW ht he K hV h hsep ho hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
