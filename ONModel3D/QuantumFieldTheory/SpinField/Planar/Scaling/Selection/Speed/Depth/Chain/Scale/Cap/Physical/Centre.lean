module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Physical
import Mathlib.Tactic.Linarith

/-! Choose both invariant coordinate systems, the common wall
and short-period width directly from the measured cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 700000 in
theorem centre (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ Δ + 4*σ < 3/2 ∧ low Q Δ (Δ+4*σ) = low Q Δ Δ ∧
        ∃ w b : Flow.Wide, 0 < w.val ∧ w.val ≤ 1/10 ∧ loss l.first.frame w.val ≤ σ ∧
          b.val = w.val*(1/2) ∧ b.val < w.val ∧ w.val < 2*w.val ∧ 2*w.val + 2*w.val ≤ 1 := by
  intro Δ s inst
  have := sector_finite s.system s.orthogonal 44
  let e := stdOrthonormalBasis ℝ (low Q Δ 44)
  let u := stdOrthonormalBasis ℝ (sector s.system s.orthogonal 44)
  obtain ⟨ht,hs⟩ := Height.Transport.physical hν hS hp hw hQ
  obtain ⟨l⟩ := layout s e u hν hS hp hw hQ ht hs
  refine ⟨_,_,l.nonempty,e,u,l,?_⟩
  filter_upwards [spectral s] with σ h
  obtain ⟨hσ,h₁,h₂⟩ := h
  obtain ⟨t,hp,hu,hl,hb,hg,ht⟩ := (widths l.first.frame hσ).exists
  have hu' : t ≤ 1 := by linarith only [hu]
  exact ⟨hσ,h₁,h₂,⟨t,hp.le,hu'⟩,⟨t/2,(half_pos hp).le,hb.le.trans hu'⟩,
    hp,hu,hl,by change t/2 = t*(1/2); rw [one_div,div_eq_mul_inv],hb,hg,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
