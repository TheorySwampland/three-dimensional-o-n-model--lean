module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Image
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Evaluation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Potentials
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The root gradient of the averaged reading given all letters. The
corner combinations without the reading have bounded moments, and with
the reading they are a potential of the letter law up to a translation
difference. So this gradient is bounded without any assumption on the
size of the reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Filter Finset
open scoped Topology

/-- The averaged reading minus its mean. -/
@[expose] def centred (ν : ProbabilityMeasure Ω) (m : ℕ) (σ : Ω) : ℝ :=
  reading m σ - ∫ τ, reading m τ ∂ν.toMeasure

theorem supported_const (R : ℕ) (c : ℝ) : Supported R fun _ => c :=
  ⟨measurable_const,⟨|c|,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩

theorem supported_centred (ν : ProbabilityMeasure Ω) (m : ℕ) : Supported (5*(2*m+1)) (centred ν m) :=
  (supported_reading m).sub (supported_const _ _)

section sum
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

private theorem layer_bound (hp : ∀ S x, 0 < entries p S x) {V : Hilbert p} {d D : ℝ}
    (hf : Decays p 2 d D (canon hp V)) (r : ℕ) :
    lpNorm ((Hilbert.tests p).expand (box r) (canon hp V r)) (2:ℕ) p.toMeasure ≤ D*exp (-(d*r)) := by
  have h₁ := (hf.summable.le_tsum r fun _ _ => mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg).trans hf.bound
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
  exact h₁

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem two_norm (V : Hilbert p) : lpNorm V (2:ℕ) p.toMeasure = ‖V‖ := by
  rw [Lp.norm_def,← toReal_eLpNorm]
  rfl

theorem decays_add (hp : ∀ S x, 0 < entries p S x) {V W : Hilbert p} {d D d' D' : ℝ} (hd : 0 < d)
    (hd' : 0 < d') (hV : Decays p 2 d D (canon hp V)) (hW : Decays p 2 d' D' (canon hp W)) :
    ∃ c > (0:ℝ), ∃ C, Decays p 2 c C (canon hp (V+W)) := by
  let c := min d d'
  have hc : 0 < c := lt_min hd hd'
  have hD : 0 ≤ D := (norm_nonneg _).trans (norm_budget hp (k := 1) le_rfl hd hV)
  have hD' : 0 ≤ D' := (norm_nonneg _).trans (norm_budget hp (k := 1) le_rfl hd' hW)
  let P (r : ℕ) := (Hilbert.sample p hp).localize (box r)
  have he (V : Hilbert p) (r : ℕ) : P (r+1) V - P r V =
      (Hilbert.tests p).expand (box (r+1)) (canon hp V (r+1)) := (expand_canon hp V (r+1)).symm
  have hr {a b : ℝ} (ha : 0 ≤ b) (hac : c ≤ a) (n : ℕ) : b*exp (-(a*n)) ≤ b*exp (-(c*n)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg n)))) ha
  refine ⟨c/2,by positivity,_,canon_decays (D := D+D') hp (V+W) hc ?_ fun r => ?_⟩
  · refine (two_norm _).trans_le ((localize_le hp (box 0) (V+W)).trans ((norm_add_le _ _).trans ?_))
    exact add_le_add (norm_budget hp (k := 1) le_rfl hd hV) (norm_budget hp (k := 1) le_rfl hd' hW)
  · have h₁ : P (r+1) (V+W) - P r (V+W) = (P (r+1) V - P r V) + (P (r+1) W - P r W) := by
      rw [map_add,map_add]
      abel
    change lpNorm (P (r+1) (V+W) - P r (V+W) : Hilbert p) (2:ℕ) p.toMeasure ≤ _
    rw [two_norm,h₁]
    refine (norm_add_le _ _).trans ?_
    rw [he,he,← two_norm,← two_norm,add_mul]
    exact add_le_add ((layer_bound hp hV (r+1)).trans (hr hD (min_le_left _ _) (r+1)))
      ((layer_bound hp hW (r+1)).trans (hr hD' (min_le_right _ _) (r+1)))

theorem gradient_add (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p) {V W : Hilbert p}
    {a b c A' B' C' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hV : Decays p 2 a A' (canon hp V))
    (hW : Decays p 2 b B' (canon hp W)) (hVW : Decays p 2 c C' (canon hp (V+W))) (i : Site) :
    Carrier.gradient hh (canon hp (V+W)) i =
      Carrier.gradient hh (canon hp V) i + Carrier.gradient hh (canon hp W) i := by
  refine (canon_gradient hp (V+W) hh hc le_rfl hVW i).unique ?_
  refine ((canon_gradient hp V hh ha le_rfl hV i).add (canon_gradient hp W hh hb le_rfl hW i)).congr_fun ?_
  intro u
  rw [map_add,map_add]

theorem gradient_budget {d : ℝ} (hd : 0 < d) : ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
      (hh : Homogeneous p) {f : ∀ r, Word A r → ℝ} {D : ℝ}, 0 < D → Decays p 2 d D f →
      ‖Carrier.gradient hh f 0‖ ≤ C*D := by
  obtain ⟨C,hC,hr⟩ := layer_budget hd
  refine ⟨2*(1+C),by positivity,?_⟩
  intro A _ _ _ p hh f D hD hf
  have hm : (0:Site) ∈ box 0 := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr
    fun j => by simp
  have hs := touch_summable hh hd le_rfl hf 0
  rw [← touch_gradient hh hd le_rfl hf hm]
  refine (Meet.Restart.Layer.difference_bound _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  obtain ⟨_,h₂,h₃⟩ := hr hh le_rfl hD hf (le_refl 0)
  have he : ∑' r, touch hh f 0 r = touch hh f 0 0 + reserve hh f 0 0 := by
    have := hs.sum_add_tsum_nat_add 1
    rw [sum_range_one] at this
    exact this.symm
  rw [he,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨k₁,k₂⟩ := packet_bound hh f (k := 2) one_le_two 0 (box (0+0))
    refine (Meet.Reading.Orbit.Moment.two_le le_rfl k₁).trans (k₂.trans ?_)
    have h₄ : ((box (0+0)).card:ℝ) = 1 := by
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
      norm_num
    rw [h₄,one_mul]
    refine le_trans ?_ hf.bound
    refine le_trans ?_ (hf.summable.le_tsum 0 fun _ _ => mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg)
    simp
  · refine (Meet.Reading.Orbit.Moment.two_le le_rfl h₂).trans (h₃.trans ?_)
    simp

end sum

theorem reported_lower {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L : ℕ}
    {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ) :
    Lower p κ := by
  rw [← h.draw]
  exact Reference.Sensor.lower _ ν h.positive.le fun σ i a => h.floor σ i a

/-- The logarithmic ratios bound the gradient of a potential. -/
theorem potential_bound {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : Lower p κ) (hh : Homogeneous p)
    {f : ∀ r, Word A r → ℝ} (hf : Potential hh f) : ‖Carrier.gradient hh f 0‖ ≤ 2*|Real.log κ| := by
  have hm : (0:Site) ∈ box 0 := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr
    fun j => by simp
  refine le_of_tendsto (hf 0).norm (.of_forall fun N => ?_)
  rw [← inside_difference (Meet.Reading.positive hp hκ) hm N]
  refine (Meet.Restart.Layer.difference_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have h₁ := stage_bound hκ hp (Nat.zero_le N) (fun _ : Word A 0 => (0:ℝ))
  have h₂ : (Hilbert.tests p).expand (box 0) (fun _ : Word A 0 => (0:ℝ)) = 0 := by
    simp [Meet.Reading.Tests.expand]
  rw [h₂,sub_zero] at h₁
  have h₃ : ((box 0).card:ℝ) = 1 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    norm_num
  have h₄ := Lp.norm_le_of_ae_bound (abs_nonneg (Real.log κ)) (f := inside_stage p 0 N) (by
    filter_upwards [h₁] with z hz
    simpa only [h₃,one_mul,abs_zero,sum_const_zero,add_zero,← Real.norm_eq_abs] using hz)
  have h₅ : measureUnivNNReal p.toMeasure = 1 := by simp [measureUnivNNReal]
  simpa only [h₅,NNReal.coe_one,Real.one_rpow,one_mul] using h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
