module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Move

/-! Transport a paired magnetic vector from a cut to its translated disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (reflect point point_apply reflect_apply)
open Cap.Scalar (Test generated generators)
open UniqueCFT.Modular (Cyclic standard)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A ε : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ} {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open NonGaussian (betaChi)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Level.Even.Sign (antipode)
open Cap.Scalar (Acts Placement)
open Metric

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    [CompleteSpace H] {B L : VonNeumannAlgebra H} {Ω x a : H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {G : Ground H} {U V : Motion H} {k : Keeps Q antipode}
    {w : ℂ} {R : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply)

theorem pull (r : Cyclic B Ω) (t : Cyclic B.commutant Ω)
    {h : Cyclic L Ω} {h' : Cyclic L.commutant Ω} {J : Set H}
    (hm : conjugate V B = L) (hv : Acts J Ω U V)
    (ha : ∃ z ∈ generated J, Quarter.Pairs h h' (V x) z 1) :
    ∃ z ∈ generated J, Quarter.Pairs r t x z 1 := by
  obtain ⟨z,hz,hp⟩ := ha
  have ht := Scalar.map_generated (K := generated J)
    V.symm.toContinuousLinearEquiv.toContinuousLinearMap isClosed_closure
    (fun _ he => Scalar.basic (hv.inverse.maps he)) hz
  refine ⟨V.symm z,ht,fun A hA => ?_⟩
  have hh : V.conjStarAlgEquiv A ∈ L := by
    rw [← hm]
    exact mem_conjugate.mpr (by rw [V.conjStarAlgEquiv.symm_apply_apply]; exact hA)
  have he := hp _ hh
  rw [expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply,V.inner_map_map,
    ← Scalar.test_move r t h h' hm hv.fixed hA] at he
  rw [expect_apply,he,← V.inner_map_map (Quarter.test r t A (π/2)) (V.symm z),V.apply_symm_apply]

theorem transmit (g : Placement G j U d k) (hR : 0 < R)
    (r : Cyclic (planeNet G.net (ball w R)) G.vacuum)
    (t : Cyclic (planeNet G.net (ball w R)).commutant G.vacuum)
    {Y : Lp ℝ 2 Q.toMeasure} (h : Relocate.Across d.scales d.conformal d.plane w hR X Y)
    (hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure)
    (hy : MemLp (fun z => exp (Y z)) 2 Q.toMeasure)
    (ha : ∃ a ∈ generated (generators j c), Quarter.Pairs G.base.1 G.base.2 (j (fieldSource hy)) a 1) :
    ∃ a ∈ generated (generators j c), Quarter.Pairs r t (j (fieldSource hx)) a 1 := by
  obtain ⟨f,hf,hm,hj⟩ := g.translate w R
  obtain ⟨l,hl,hn,hi⟩ := Disk.Covers.inverse g.invert hR
  have hu := Scalar.translation k g.sign hf c d.conformal w hj
  have hv := Scalar.inversion k g.sign hl d (Disk.pole R) (Disk.circle_pos hR) hi
  have he : f.symm (j (fieldSource hx)) = j ((Disk.shiftKeeps d.conformal w).symm.act (fieldSource hx)) := by
    apply f.symm_apply_eq.mpr
    rw [hj,Keeps.act_symm]
  have hh : conjugate f⁻¹ (planeNet G.net (ball w R)) = planeNet G.net (ball 0 R) := by
    rw [← hm,UniqueCFT.Geometry.Wedge.conjugate_inv]
  let e := g.half.moved hv.inverse (by rw [← hn,UniqueCFT.Geometry.Wedge.conjugate_inv] :
    conjugate l⁻¹ (G.net.cut 0) = planeNet G.net (ball 0 R))
  have hz := pull (h := G.base.1) (h' := G.base.2) (x := f.symm (j (fieldSource hx)))
    e.cyclic e.dual hn hv (by rw [he,hi,h.source id measurable_id hx hy]; exact ha)
  exact pull r t hh hu.inverse hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin
end
