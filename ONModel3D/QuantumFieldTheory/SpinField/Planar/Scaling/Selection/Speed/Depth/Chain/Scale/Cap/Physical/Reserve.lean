module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Ample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Centre
import Mathlib.Tactic.Linarith

/-! Choosing the first insertion parameters does not change its
period. The same width controls the gap loss for every subsequent
template of larger ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

theorem loss_le {κ ι : Type} {F : Flow.Frame κ} {G : Flow.Frame ι} {x : ℝ} (hx : 0 ≤ x)
    (h : F.ratio.val ≤ G.ratio.val) : loss G x ≤ loss F x := by
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (by norm_num) Volume.unitVolume_pos.le)) hx
  exact inv_anti₀ (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))
    (add_le_add le_rfl (max_le_max le_rfl
      (mul_le_mul_of_nonneg_left (Real.log_le_log F.ratio.property h) (by norm_num))))

set_option maxHeartbeats 800000 in
theorem reserve (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound ∧
      ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ Δ + 4*σ < 3/2 ∧ low Q Δ (Δ+4*σ) = low Q Δ Δ ∧
        ∃ w b : Flow.Wide, 0 < w.val ∧ w.val ≤ 1/10 ∧
          (∀ {ι : Type} (G : Flow.Frame ι), ((3^l.a:ℕ):ℝ) ≤ G.ratio.val → loss G w.val ≤ σ) ∧
          b.val = w.val*(1/2) ∧ b.val < w.val ∧ w.val < 2*w.val ∧ 2*w.val + 2*w.val ≤ 1 := by
  intro Δ s inst
  obtain ⟨n,m,h,e,u,l,ht⟩ := centre hν hS hp hw hQ
  obtain ⟨a,he,ha⟩ := l.ample
  refine ⟨n,m,h,e,u,a,ha,?_⟩
  filter_upwards [ht] with σ hσ
  obtain ⟨hσ,hsmall,hgap,w,b,hpos,hwidth,hl,hr⟩ := hσ
  refine ⟨hσ,hsmall,hgap,w,b,hpos,hwidth,fun {_} G hG => (loss_le hpos.le ?_).trans hl,hr⟩
  rw [he] at hG
  change l.first.frame.period ^ l.first.frame.long ≤ G.ratio.val
  rw [l.first.long,l.first.period,pow_one]
  exact hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
