module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Move

/-! Quarter perturbations in a translated disk determine the form on the magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross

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

open Cap.Scalar (Chart)
open UniqueCFT.Modular (polar)

theorem Full.move {S : Set H} {b : Chart B Ω U S d k} (h : Full b)
    (hv : Acts S Ω U V) (hm : conjugate V B = L) : Full (b.moved hv hm) := by
  intro a ha
  have hi : conjugate V⁻¹ L = B := by rw [← hm,UniqueCFT.Geometry.Wedge.conjugate_inv]
  apply Origin.pull (h := b.cyclic) (h' := b.dual) _ _ hi hv.inverse
  change Matches b.cyclic b.dual (generated S) (V.symm (V _))
  rw [V.symm_apply_apply]
  exact h a ha

theorem disk (g : Placement G j U d k) (h : Full g.half) (w : ℂ) (hR : 0 < R) :
    ∃ b : Chart (planeNet G.net (ball w R)) G.vacuum U (generators j c) d k, Full b := by
  obtain ⟨v,hv,hm,hj⟩ := g.invert hR
  obtain ⟨r,hr,hn,hi⟩ := g.translate w R
  have ha := Scalar.inversion k g.sign hv d (Disk.pole R) (Disk.circle_pos hR) hj
  have hb := Scalar.translation k g.sign hr c d.conformal w hi
  exact ⟨_,(h.move ha hm).move hb hn⟩

theorem uniqueness (g : Placement G j U d k) (h : Full g.half) (w : ℂ) (hR : 0 < R)
    (r : Cyclic (planeNet G.net (ball w R)) G.vacuum)
    (t : Cyclic (planeNet G.net (ball w R)).commutant G.vacuum)
    (he : ∀ x ∈ generators j c, polar (standard r t) x ∈ generated (generators j c))
    {z : H} (hz : Fixed r t (generated (generators j c)) z) :
    ∀ x ∈ generated (generators j c), ⟪z,x⟫_ℂ = 0 := by
  obtain ⟨b,hb⟩ := disk g h w hR
  have hΩ : ‖G.vacuum‖ = 1 := by rw [← g.unit,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  have hK : G.vacuum ∈ generated (generators j c) :=
    Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩
  exact complete b hb hΩ hK he hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross
end
