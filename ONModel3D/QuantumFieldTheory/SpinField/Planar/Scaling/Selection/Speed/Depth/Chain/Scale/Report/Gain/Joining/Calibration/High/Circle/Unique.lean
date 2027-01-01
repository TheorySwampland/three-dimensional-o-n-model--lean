module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Inverse

/-! The three inverses and uniqueness on the past hold in a single
neighborhood independent of the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

variable [CompleteSpace H] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {o : X}
    {G : X → (κ → ℝ) →L[ℝ] κ → ℝ} {R : X → Mass F u →L[ℝ] κ → ℝ}

theorem regular (hG : AnalyticAt ℝ G o) (hR : AnalyticAt ℝ R o)
    (h₀ : G o = m.g.comp m.f) (hr : R o = m.r) :
    ∀ᶠ v in 𝓝 o,
      let Z := system (m.a • h.positive) (p.column η) (G v) (R v)
      let w := stream (m.a • h.positive) (p.column η) (G v) (R v)
      IsUnit (G v) ∧ IsUnit Z ∧ Separates Z (probe m) ∧
        IsUnit (now (probe m) w m.S) ∧ IsUnit (previous (probe m) w m.S) := by
  let : FiniteDimensional ℝ U := m.finite
  have ht := (system_analytic (m.a • h.positive) (p.column η) hG hR).continuousAt.tendsto
  have hZ : IsUnit (system (m.a • h.positive) (p.column η) (G o) (R o)) := by
    rw [h₀,hr]
    exact base_unit m
  have hw := stream_analytic hG hR hZ
  have h1 := (now_analytic (probe m) m.S hw).continuousAt.tendsto
  have h2 := (previous_analytic (probe m) m.S hw).continuousAt.tendsto
  have h3 := ht
  rw [h₀,hr] at h3
  have hs := separates_near (Causal.of_sum (positive_sum h m.a)) (tariff m)
    (tariff_nonneg m) (past_bound m) h3
  rw [h₀,hr,stream_base,now_base] at h1
  rw [h₀,hr,stream_base] at h2
  have hu : IsUnit (G o) := h₀.symm ▸ m.control.unit
  exact (hG.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hu)).and
    ((ht.eventually (Units.isOpen.mem_nhds hZ)).and (hs.and
      ((h1.eventually (Units.isOpen.mem_nhds isUnit_one)).and
        (h2.eventually (Units.isOpen.mem_nhds (previous_unit m))))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
