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
  root : Tolerance ε
  top : Outer (ε/2)
  upper : Tolerance top.need
  middle : Outer (top.need/2)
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
  obtain ⟨b⟩ := tolerance hε
  obtain ⟨t⟩ := outer (half_pos hε)
  obtain ⟨u⟩ := tolerance t.need_pos
  obtain ⟨s⟩ := outer (half_pos t.need_pos)
  obtain ⟨a⟩ := tolerance s.need_pos
  obtain ⟨q₀,hq₀,h⟩ := designs hν ht hη hB hg hA (half_pos s.need_pos)
  refine ⟨q₀,hq₀,fun q hq => ?_⟩
  filter_upwards [h q hq,eventually_gt_atTop 0] with m hm hm'
  filter_upwards [hm,t.fits hν hη hB hg q hm',s.fits hν hη hB hg q hm'] with p hp ht hs
  exact ⟨⟨b,t,u,s,a,hp.some,ht.some,hs.some⟩⟩

theorem Layout.middle_le (X : Layout ν ε q r m) : X.middle.need/2 ≤ X.top.need/2 :=
  (half_le_self X.middle.need_pos.le).trans X.middle.le

theorem Layout.top_le (X : Layout ν ε q r m) : X.middle.need/2 ≤ ε/2 :=
  X.middle_le.trans ((half_le_self X.top.need_pos.le).trans X.top.le)

variable {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

structure Ready (X : Layout ν ε q r m) (P : Plan H (volume : Measure (Heights q))) : Prop where
  grid : Menu X.D P
  precise : Draw.Precise P ν r m (X.D.test.τ/2)
  top : Split.Frozen P ν r m X.top.t.δ
  middle : Split.Frozen P ν r m X.middle.t.δ

theorem Layout.ready (X : Layout ν ε q r m) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {P : Plan H (volume : Measure (Heights q))}, P.Accurate R d → Ready X P := by
  obtain ⟨R,d,hR,hd,h⟩ := X.D.menu hν
  obtain ⟨S,e,_,he,hp⟩ := Draw.grid_copy q r m (half_pos X.D.test.reserve)
  obtain ⟨a,ha,hu⟩ := Split.freeze_cost q r m X.top.t.positive
  obtain ⟨b,hb,hv⟩ := Split.freeze_cost q r m X.middle.t.positive
  refine ⟨max R S,min (min d e) (min a b),hR.trans_le (le_max_left _ _),
    lt_min (lt_min hd he) (lt_min ha hb),?_⟩
  intro H _ _ _ P hP
  exact ⟨h (accuracy hP (le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _))),
    hp (accuracy hP (le_max_right _ _) ((min_le_left _ _).trans (min_le_right _ _))) hν,
    hu (accuracy hP le_rfl ((min_le_right _ _).trans (min_le_left _ _))) hν,
    hv (accuracy hP le_rfl ((min_le_right _ _).trans (min_le_right _ _))) hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
