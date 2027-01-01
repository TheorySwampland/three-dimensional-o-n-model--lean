module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Ample

import Mathlib.Tactic.NormNum

/-! Keep the full clearance of the outer template when reselecting
the short frame for the physical response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label averaged)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Radial.Magnetic.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))

set_option maxHeartbeats 1400000 in
theorem guarded_layout (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (ht : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Height.Transport.Samples hν hS p Q M m) :
    ∃ l : Layout hν S p s e u, l.Projected ∧ 64 ≤ l.R.val*l.A := by
  obtain ⟨R,hR,C,hC,hm,D,hD,q,hq,hh⟩ :=
    Height.Transport.eliminate_of_contours hν hS hp hw hQ s.system ht hs
  obtain ⟨δ,hδ,hδ',hl,h⟩ := Short.cubic hν hS hp hQ s.system
    (Meet.Restart.scales s.system.covariance) hR hC hD hq hm hh
  obtain ⟨c₀,hc⟩ := s.prepare e hν hS hp hQ hR
  let c := averaged s.system s.orthogonal e c₀
  obtain ⟨M,hM,hB⟩ := h e c
  let A := max 4096 (64/R.val)
  have hA : 4096 ≤ A := le_max_left _ _
  have hRA : 64 ≤ R.val*A := (div_le_iff₀' R.property).mp (le_max_right _ _)
  have h₃ : 1 < (3:ℕ) := by decide
  have hf := projected_ready hc.symmetrize hν hS hp hw hQ hA
  obtain ⟨a,ha,hb,d,hp',hr,he⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt h₃).eventually (hB.and hf))).exists
  have hg : ∀ᶠ B : ℕ in atTop, ∃ d : κ → Outside →₀ ℝ,
      Wall hν S p s R e c (averaged s.system s.orthogonal e d) A M C δ B := by
    filter_upwards [hB,hf] with B hw₀ hd
    obtain ⟨d₀,_,hr₀,he₀⟩ := hd
    exact ⟨d₀,hr₀,he₀,hw₀.1,fun τ => hw₀.2 _ τ hr₀.gram hr₀.outer.norm hr₀.outer.error⟩
  have hd : Wall hν S p s R e c (averaged s.system s.orthogonal e d) A M C δ (3^a) :=
    ⟨hr,he,hb.1,fun τ => hb.2 _ τ hr.gram hr.outer.norm hr.outer.error⟩
  obtain ⟨f⟩ := hd.first u hR (one_lt_pow₀ h₃ ha.ne')
  exact ⟨⟨R,hR,A,hA,(by norm_num : (2:ℝ) ≤ 64).trans hRA,C,hC,M,hM,δ,⟨hδ,hδ'⟩,hl,c₀,d,a,ha,hd,f,
    fun b h => (eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt h).eventually hg)⟩,hp',hRA⟩

variable {s e u} {hν : IsFreeBoundaryState betaChi ν}

theorem Layout.Projected.with_guard {l : Layout hν S p s e u} (hl : l.Projected) (hg : 64 ≤ l.R.val*l.A) :
    ∃ a : Layout hν S p s e u, a.Projected ∧ 64 ≤ a.R.val*a.A ∧
      Flow.Room.Spacious a.first.frame a.first.tuning a.first.frame.bound := by
  have := fixedEigen_finite s.system s.orthogonal 3
  let y := stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3)
  let c := averaged s.system s.orthogonal e l.c
  let d := averaged s.system s.orthogonal e l.d
  have hb : 1 < ((3^l.a:ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (3:ℕ)) l.depth.ne'
  obtain ⟨T,hT,hw⟩ := l.wall.weight.exists
  let a := Flow.configure Δ l.A c d hb one_ne_zero hT
  obtain ⟨k,hk⟩ := (l.wall.ready.result u y hb one_ne_zero (pow_one _) hT hw).exists
  obtain ⟨N,hn,hs,hample⟩ := Flow.Room.prepareWide (a.frame k 0 le_rfl)
  obtain ⟨K,⟨hK,⟨z⟩⟩,ha⟩ := ((hk N hn hs).and hample).exists
  let f := Template.of_result l.small hb one_ne_zero hT k hK N hn z
  let N₀ : Flow.Tuning κ := {N with normal := z.normal, vacuum := z.vacuum}
  have hr : Flow.Ready s e c d f.frame.protect f.frame.ratio.val := by
    rw [f.protect,f.ratio,pow_one]
    exact l.wall.ready
  let first : First s e u l.R l.A (3^l.a) c d :=
    ⟨f.frame,N₀,f.period,f.long,f.protect,f.ends,f.small,f.placement,hn,
      fun w => hr.calibration u w z.bound z.valid.fit z.valid.soft z.valid.paid hn z.valid.prints⟩
  exact ⟨{l with first},hl,hg,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
