module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Omitted

/-! Use the same finite weight for the original and every translated test in the moving window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Filter Real Reference Meet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}

set_option maxHeartbeats 1200000 in
theorem paired (ha : PositiveScale l a) (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hh : ∀ s i, Homogeneous (q s i)) (hc : ∀ i, Lattice.Compatible (U i))
    (hs : Screened l T q hq) (hr : Ready l a T q hq U k) :
    Paired l a T q hq U k := by
  obtain ⟨c,hc₀,C,hC,hs⟩ := hs
  intro B hB
  obtain ⟨B',hB',r,hr,d,hd,D,hD,h⟩ := hr B hB
  obtain ⟨H,hH,hg⟩ := Scale.grants ha hD k B'
  refine ⟨H,hH,fun L => ?_⟩
  obtain ⟨P,hP⟩ := Scale.allowance ha hB hC.le hc₀ hd hD k B' L
  filter_upwards [h P,hg,hP,Scale.room ha hB hB',hs] with s ht hg hP hm hs i hi h₁ h₂ x hx
  obtain ⟨G,hG,hR,hW⟩ := ht i hi h₁ h₂ x hx
  have hb : Energy.Budget (q s i) G k r d (exp (D*window a s)) :=
    ⟨hh s i,hd,exp_pos _,hG⟩
  exact actual hb (hs i h₁) hc₀ hC.le hm.1 hm.2 (by omega) (hc i) hR hW hg.1 hg.2 hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
