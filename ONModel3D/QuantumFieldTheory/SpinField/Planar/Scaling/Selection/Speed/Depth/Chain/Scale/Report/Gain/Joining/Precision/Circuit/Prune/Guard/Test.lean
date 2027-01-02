module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Step
import Mathlib.Tactic.Linarith

/-! Products of bounded nonnegative field tests stay local to the union of the supports. Inner and exterior balls restrict the tests to the required fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open Precision.Forest (value)
open Shield.Raw.Gate (discount)
open Reference Recovery.Letter
open Real (exp)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H : Field 2 → ℝ}
    {x : Point 2} {r : Spacing} {L M : ℝ}

def GuardTest (μ : FieldLaw 2) (U : Set Volume.Space) (X : Field 2 → ℝ) : Prop :=
  Capped μ.toMeasure X ∧ (0 ≤ᵐ[μ.toMeasure] X) ∧ Measurable[info (Volume.center ⁻¹' U)] X

theorem GuardTest.unit (μ : FieldLaw 2) (U : Set Volume.Space) : GuardTest μ U 1 :=
  ⟨⟨measurable_const,1,.of_forall fun _ => by simp⟩,.of_forall fun _ => zero_le_one,
    measurable_const⟩

theorem GuardTest.enlarge (h : GuardTest μ U X) (hu : U ⊆ S) : GuardTest μ S X :=
  ⟨h.1,h.2.1,h.2.2.mono (info_mono (Set.preimage_mono hu)) le_rfl⟩

theorem GuardTest.mul (h : GuardTest μ U X) (g : GuardTest μ S Y) :
    GuardTest μ (U ∪ S) (X*Y) :=
  ⟨h.1.mul g.1,(h.2.1.and g.2.1).mono fun _ hh => mul_nonneg hh.1 hh.2,
    (h.enlarge Set.subset_union_left).2.2.mul (g.enlarge Set.subset_union_right).2.2⟩

theorem GuardTest.inside (h : GuardTest μ U X) (hu : U ⊆ Metric.ball (Volume.center x) (L/2)) :
    Measurable[info (within x L)] X := by
  refine h.2.2.mono (info_mono ?_) le_rfl
  intro z hz
  have hb := Metric.mem_ball.mp (hu hz)
  rw [Volume.dist_center] at hb
  exact hb.le

theorem GuardTest.outside (h : GuardTest μ S H) (hd : Disjoint (Metric.ball (Volume.center x) (2*L)) S)
    {r₀ : ℝ} (hr : r₀ ≤ 2*L) : Measurable[info (beyond x r₀)] H := by
  refine h.2.2.mono (info_mono ?_) le_rfl
  intro z hz
  have hb : Volume.center z ∉ Metric.ball (Volume.center x) (2*L) :=
    fun h₀ => Set.disjoint_left.mp hd h₀ hz
  rw [Metric.mem_ball,Volume.dist_center,not_lt] at hb
  exact hr.trans hb

variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {δ t K : ℝ} {R : Spot → Prop}

theorem Leg.guardTest (h : Leg R μ V δ t K U X) : GuardTest μ U X := by
  obtain ⟨w,_,hu,rfl⟩ := h
  have hm := w.measured μ V δ t 0
  have hleg : Measurable[info (w.shell t 0)] (w.leg μ V δ t K) := by
    let _ : MeasurableSpace (Field 2) := info (w.shell t 0)
    exact hm.abs.mul measurable_const
  have hloc : Measurable[info (Volume.center ⁻¹' U)] (w.leg μ V δ t K) := by
    refine hleg.mono (info_mono ?_) le_rfl
    intro z hz
    apply hu
    rw [Spot.tube,Metric.mem_ball,Volume.dist_center]
    rw [Spot.shell,Spot.size_zero] at hz
    have hl : radius (z-w.y) < w.R := hz.2
    linarith! only [hl,w.start]
  obtain ⟨_,C,hC⟩ := w.capped μ V δ t 0
  refine ⟨⟨hloc.mono (info_le _) le_rfl,C * exp (-K/2),?_⟩,
    .of_forall fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le,hloc⟩
  filter_upwards [hC] with ω hω
  rw [Spot.leg,abs_mul,abs_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hω (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
