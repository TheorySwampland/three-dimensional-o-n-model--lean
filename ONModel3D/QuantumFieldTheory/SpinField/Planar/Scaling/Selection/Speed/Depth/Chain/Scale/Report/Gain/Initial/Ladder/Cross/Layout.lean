module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Outer

/-! A simultaneous choice of the three levels of tests. The first
switch to complete letters leaves a perturbation allowance on the
finest tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian Critical Filter
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window
open Recovery.Letter.Piece (Heights)
open Recovery.Letter.Quantize (Plan)

structure Layout (ν : Mesh.Grid.Law) (ε : ℝ) (q r : ℕ) (m : ℝ) where
  top : Outer ε
  middle : Outer top.need
  bottom : Tolerance middle.need
  D : Design ν (middle.need/2) q r m
  wide : top.Fits ν q r m
  narrow : middle.Fits ν q r m

variable {ν : Mesh.Grid.Law} {ε η B m : ℝ} {q r : ℕ}

theorem layouts (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hB : 0 < B) (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r)
    (hA : Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ᶠ m : ℝ in atTop, ∀ᶠ p : ℕ in atTop,
      Nonempty (Layout ν ε q (3^p) m) := by
  obtain ⟨t⟩ := outer hε
  obtain ⟨s⟩ := outer t.need_pos
  obtain ⟨a⟩ := tolerance s.need_pos
  obtain ⟨q₀,hq₀,h⟩ := designs hν ht hη hB hg hA (half_pos s.need_pos)
  refine ⟨q₀,hq₀,fun q hq => ?_⟩
  filter_upwards [h q hq,eventually_gt_atTop 0] with m hm hm'
  filter_upwards [hm,t.fits hν hη hB hg q hm',s.fits hν hη hB hg q hm'] with p hp ht hs
  exact ⟨⟨t,s,a,hp.some,ht.some,hs.some⟩⟩

variable {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

structure Ready (X : Layout ν ε q r m) (P : Plan H (volume : Measure (Heights q))) : Prop where
  grid : Menu X.D P
  top : Split.Frozen P ν r m X.top.t.δ
  middle : Split.Frozen P ν r m X.middle.t.δ

theorem Layout.ready (X : Layout ν ε q r m) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {P : Plan H (volume : Measure (Heights q))}, P.Accurate R d → Ready X P := by
  obtain ⟨R,d,hR,hd,h⟩ := X.D.menu hν
  obtain ⟨a,ha,hu⟩ := Split.freeze_cost q r m X.top.t.positive
  obtain ⟨b,hb,hv⟩ := Split.freeze_cost q r m X.middle.t.positive
  refine ⟨R,min d (min a b),hR,lt_min hd (lt_min ha hb),?_⟩
  intro H _ _ _ P hp
  exact ⟨h (accuracy hp le_rfl (min_le_left _ _)),
    hu (accuracy hp le_rfl ((min_le_right _ _).trans (min_le_left _ _))) hν,
    hv (accuracy hp le_rfl ((min_le_right _ _).trans (min_le_right _ _))) hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
