module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Select the guarded projected short wall before the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology


variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 1400000 in
theorem width_at_guard (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound ∧ l.Projected ∧ 64 ≤ l.R.val*l.A ∧
      ∀ᶠ σ in 𝓝[>] (0:ℝ),
        ∃ w : CutWidths l.a σ, ∃ θ : Flow.Wide, w.outer.val < θ.val ∧
          θ.val ≤ 1/10 ∧ loss l.first.frame θ.val ≤ σ := by
  intro Δ s inst
  have := sector_finite s.system s.orthogonal 44
  let e := stdOrthonormalBasis ℝ (low Q Δ 44)
  let u := stdOrthonormalBasis ℝ (sector s.system s.orthogonal 44)
  obtain ⟨ht,hs⟩ := Height.Transport.physical hν hS hp hw hQ
  obtain ⟨l,hl,hm⟩ := guarded_layout s e u hν hS hp hw hQ ht hs
  obtain ⟨a,hp',hg,hr⟩ := hl.with_guard hm
  refine ⟨_,_,a.nonempty,e,u,a,hr,hp',hg,?_⟩
  filter_upwards [spectral s] with σ h
  obtain ⟨hσ,_,_⟩ := h
  obtain ⟨t,hpos,hu,hL,hb,hg,ht⟩ := (widths a.first.frame hσ).exists
  have hu' : t ≤ 1 := by linarith only [hu]
  let θ : Flow.Wide := ⟨t,hpos.le,hu'⟩
  let w : Flow.Wide := ⟨t/2,(half_pos hpos).le,hb.le.trans hu'⟩
  let b : Flow.Wide := ⟨t/2/2,(half_pos (half_pos hpos)).le,
    (half_lt_self (half_pos hpos)).le.trans w.le_one⟩
  have hwid : b.val = w.val*(1/2) := by change t/2/2 = t/2*(1/2); rw [one_div,div_eq_mul_inv]
  have hL' : loss a.first.frame (t/2) ≤ σ := by
    have hh : loss a.first.frame (t/2) = loss a.first.frame t / 2 := by
      unfold loss
      rw [div_mul_eq_mul_div]
    rw [hh]
    exact (div_le_self (Letter.Period.Magnetic.Placement.loss_nonneg _ hpos.le)
      (by norm_num : (1:ℝ) ≤ 2)).trans hL
  refine ⟨⟨w,b,half_pos hpos,hb.le.trans hu,hwid,half_lt_self (half_pos hpos),
    ?_,?_,fun {_} G hG => (loss_le (half_pos hpos).le ?_).trans hL'⟩,θ,hb,hu,hL⟩
  · change t/2 < 2*(t/2)
    linarith only [hg]
  · change 2*(t/2) + 2*(t/2) ≤ 1
    linarith only [ht]
  change a.first.frame.period ^ a.first.frame.long ≤ G.ratio.val
  rw [a.first.long,a.first.period,pow_one]
  exact hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
