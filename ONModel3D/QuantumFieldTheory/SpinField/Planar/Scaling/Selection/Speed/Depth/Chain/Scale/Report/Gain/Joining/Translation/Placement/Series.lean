module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Install

/-! Pass the central and exterior information tests on each physical trial to the full placement requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

variable [MeasurableSpace A] [MeasurableSingletonClass A] {s : ℕ → ℕ}
    {P : ℕ → Sensor (Field 2) A} {T : ℕ → Tilt A}

def Installed (μ : FieldLaw 2) (U : Reader A) (s : ℕ → ℕ)
    (P : ℕ → Sensor (Field 2) A) (T : ℕ → Tilt A) : Prop :=
  ∀ᶠ m in atTop, ∃ d : Outer μ U m (s m) (T m).zone, P m = install d

omit [MeasurableSingletonClass A] in
theorem Installed.central_eq (h : Installed μ U s P T) :
    ∀ᶠ m in atTop, ∀ i ∈ box (s m), ∀ ω, (P m).read ω i = U.sensor.read ω i := by
  filter_upwards [h] with m hm i hi ω
  obtain ⟨d,hd⟩ := hm
  rw [hd,central d hi]

theorem Installed.placement (h : Installed μ U s P T)
    (hs : Tendsto s atTop atTop) (hu : Tight U) (hb : ∀ m, (T m).base = (P m).draw μ) :
    Placement μ U P T := by
  refine ⟨hb,?_,?_⟩
  · intro V
    filter_upwards [h.central_eq,hs.eventually (StatisticalMechanics.eventually_subset_box V)]
      with m hm hv i hi
    exact hm i (hv hi)
  intro L hL
  have hl := (rate_top hL).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hl.eventually h] with n hn i hi hx a
  obtain ⟨d,hd⟩ := hn
  change P (L*(n+1)) = install d at hd
  rw [hd]
  refine accessible hu d hi ?_ hx a
  change n ≤ L*(n+1)/16
  have he := Nat.mul_le_mul_right (n+1) hL
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
