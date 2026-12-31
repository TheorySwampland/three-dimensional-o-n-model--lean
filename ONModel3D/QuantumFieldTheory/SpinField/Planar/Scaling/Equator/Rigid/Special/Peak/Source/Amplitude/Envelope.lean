module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Convex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single amplitude envelope gives a common partition
function bound. The exact finite change of correction from
zero length controls both moving sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Optics (window)
open Expansion (affine Segment)
open Equator.Quiet.Profile.Insertion (Frame cut_mem)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ}

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))

include h

include A in
theorem mass (hB : 0 < B) :
    ∃ M : ℝ, ∀ᶠ i in u, ∀ {f L : Point 2 → ℝ} {y : Point 2} {H : ℝ},
      Input B H f L y → Segment (F i) (window f i) (window f i) (2*B) M := by
  let g := fun z => 2*B*Decay.density z
  have hc : Continuous g := continuous_const.mul Decay.smooth
  have hg (i : ℕ) : Decay.Applied (2*B) (window g i) := by
    refine Surface.applied (by positivity) hc.measurable (fun z => ⟨?_,le_rfl⟩) i
    exact mul_nonneg (by positivity) (Decay.positive _).le
  have ht := (Decay.partition_limit A h.setup (Eventually.of_forall hg)
    (Optics.window_tracks h.setup.large hc)).1
  refine ⟨Cloud.partition A g + 1,?_⟩
  filter_upwards [ht.eventually_le_const (lt_add_one _),h.setup.smooth] with i hi hi' f L y H he
  have hp (t : ℝ) (ht : |t| ≤ 1) : Decay.Applied (2*B) (affine (window f i) (window f i) t) := by
    have hf := he.smooth.continuous
    rw [← Surface.window_affine]
    exact Surface.applied (by positivity) (hf.add (hf.const_smul t)).measurable (he.field ht) i
  have hf := ((hp 0 (by simp)).compact.choose_spec.positive).toCompactSource
  simp only [affine,zero_smul,add_zero] at hf
  have hv := h.setup.free
  rw [← h.setup.state i] at hv
  refine ⟨hv,hi',hf,hf,fun t ht => (hp _ ht).compact.choose_spec.positive,fun t ht => ?_⟩
  refine (Frame.mass_mono hv hi' (hp _ ht).compact.choose_spec.1.compact
    (hg i).compact.choose_spec.1.compact (hp _ ht).2 ?_).trans hi
  rw [← Surface.window_affine]
  exact fun z => mul_le_mul_of_nonneg_right (he.field ht z).2 (cut_mem _ _).1

theorem lengths (H : ℝ) :
    ∃ D : ℝ, ∀ {L : Point 2 → ℝ} {p : Point 2} {z : ℕ → Site},
      Continuous L → |L p| ≤ H → Tendsto (fun i => (F i).position (z i)) u (𝓝 p) →
        ∀ᶠ i in u, |(F i).correction 1 (z i) L/a i| ≤ D := by
  obtain ⟨D,_,hD⟩ := Expansion.unit_charge (p := 0) (w := 0) (s := 0) h tendsto_const_nhds
  refine ⟨|Reference.shiftValue φ 1| * H + 1 + D,?_⟩
  intro L p z hl hp hz
  have ht := Tangent.finite_change (v := 0) (s := 0) (b := fun _ => 1)
    h tendsto_const_nhds ((hl.tendsto _).comp hz)
  rw [sub_zero] at ht
  have he := (abs_mul (Reference.shiftValue φ 1) (L p)).trans_le
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  filter_upwards [hD,ht.abs.eventually_le_const (he.trans_lt (lt_add_one _))] with i hi hi'
  change |((F i).coefficient 1 (L ((F i).position (z i))) - (F i).coefficient 1 0)/a i| ≤ _ at hi'
  rw [sub_div] at hi'
  rw [Frame.correction_eq]
  have hh := abs_sub_le ((F i).coefficient 1 (L ((F i).position (z i)))/a i)
    ((F i).coefficient 1 0/a i) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add hi' hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
