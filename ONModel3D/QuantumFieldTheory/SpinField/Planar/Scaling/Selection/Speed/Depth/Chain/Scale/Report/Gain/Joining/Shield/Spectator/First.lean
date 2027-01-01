module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cost

/-! Choose the actual short unit before paying the endpoint cost. Every sufficiently large cost remains available for that same choice of unit and wall. -/

@[expose] public section
noncomputable section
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


variable {s e u} {hν : IsFreeBoundaryState betaChi ν}

abbrev Layout.Panel (l : Layout hν S p s e u) :=
  First s e u l.R l.A (3^l.a) (averaged s.system s.orthogonal e l.c)
    (averaged s.system s.orthogonal e l.d)

theorem Layout.panels (l : Layout hν S p s e u) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∃ f : l.Panel,
      f.frame.ends.unit.val = (((3^l.a:ℕ):ℝ)^k)⁻¹ ∧ f.frame.cost = T ∧
      Flow.Room.Spacious f.frame f.tuning f.frame.bound := by
  have := fixedEigen_finite s.system s.orthogonal 3
  let y := stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3)
  let c := averaged s.system s.orthogonal e l.c
  let d := averaged s.system s.orthogonal e l.d
  have hb : 1 < ((3^l.a:ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (3:ℕ)) l.depth.ne'
  filter_upwards [l.wall.ready.after_unit u y hb one_ne_zero (pow_one _)] with k hk
  filter_upwards [l.wall.weight] with T ht
  obtain ⟨hT,hw⟩ := ht
  let a := Flow.configure Δ l.A c d hb one_ne_zero hT
  obtain ⟨N,hn,hs,hample⟩ := Flow.Room.prepareWide (a.frame k 0 le_rfl)
  obtain ⟨K,⟨hK,⟨z⟩⟩,ha⟩ := ((hk T hT hw N hn hs).and hample).exists
  let f := Template.of_result l.small hb one_ne_zero hT k hK N hn z
  let N₀ : Flow.Tuning κ := {N with normal := z.normal, vacuum := z.vacuum}
  have hr : Flow.Ready s e c d f.frame.protect f.frame.ratio.val := by
    rw [f.protect,f.ratio,pow_one]
    exact l.wall.ready
  let first : First s e u l.R l.A (3^l.a) c d :=
    ⟨f.frame,N₀,f.period,f.long,f.protect,f.ends,f.small,f.placement,hn,
      fun w => hr.calibration u w z.bound z.valid.fit z.valid.soft z.valid.paid hn z.valid.prints⟩
  exact ⟨first,rfl,rfl,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
