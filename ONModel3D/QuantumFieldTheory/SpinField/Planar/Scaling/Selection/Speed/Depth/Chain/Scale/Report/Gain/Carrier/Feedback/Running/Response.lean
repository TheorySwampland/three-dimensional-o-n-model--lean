module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Detector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare a finite detector with the sum of its linear responses
to the local potential differences. The temporal cutoff diverges,
and the estimate is uniform over translates of the interval. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter Finset MeasureTheory NonGaussian Reference
open Selection.Meet.Reading (record positive project)
open Selection.Meet.Clipping (direct)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (vector_apply point point_moment)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming vector → detectorVector
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming weight → detectorWeight
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Interval series)
open Real (log)
open scoped Classical

universe u

private theorem detector_error {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {κ : ℝ} {p q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (D : Detector A X) {N s t : ℕ} (hN : D.sites ⊆ box N) (hs : N ≤ s)
    (f g : ℕ → ∀ r, Word A r → ℝ) {C : ℝ}
    (h : ∀ x, |direct (record (p 0) (q 0) (box N)) (point x) -
      series hc hκ hq hs t (point x) (Relative.energies p q f g m s)| ≤ C) :
    ‖D.read (p 0) - D.read (q 0) -
      ∑ i ∈ range t, detectorVector hc hκ hq hs D hN i (Relative.variation (p i) (q i) (f i) (g i))‖ ≤
        C*detectorWeight D hN := by
  have he (x : Word A N) : direct (record (p 0) (q 0) (box N)) (point x) =
      entries (p 0) (box N) x - entries (q 0) (box N) x := by
    change ∑ y : Word A N, (entries (p 0) (box N) y - entries (q 0) (box N) y) * point x y = _
    simp [point,mul_ite]
  rw [Chain.detector_box_sub D hN]
  simp_rw [vector_apply]
  rw [sum_comm,← sum_sub_distrib,detectorWeight,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_smul,← sub_smul,norm_smul,Real.norm_eq_abs,← he]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem detector_response {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∃ C₀ > (0:ℝ),
    ∀ κ > (0:ℝ), ∀ m k : ℕ, 2 ≤ k → ∀ d₀ > (0:ℝ), ∀ D₀ > (0:ℝ),
    ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ J a N : ℕ, 2*k ≤ J →
    ∃ C > (0:ℝ), ∀ d : ℝ, 0 < d → d ≤ δ →
    ∃ t : ℕ, 1-log d ≤ (t:ℝ) ∧ (t:ℝ) ≤ C₀*(1-log d) ∧
    ∃ s : ℕ, ∃ h : N ≤ s, t+2*N+4 ≤ s ∧ H*(1+(N:ℝ)+(1-log d)) ≤ s ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {K : Channel (width m) A} {ε : ℝ} {p q : ℕ → Letters A}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t (2*J) a d p q)
      {f g : ℕ → ∀ r, Word A r → ℝ},
      (0:Site) ∉ K.cell → 0 < m → ε ≤ η →
      Relative.Budget k d₀ D₀ t p f → Relative.Budget k d₀ D₀ t q g →
      ∀ (D : Detector A X) (hN : D.sites ⊆ box N),
      ‖D.read (p 0) - D.read (q 0) - ∑ i ∈ range t, detectorVector hc hκ I.right h D hN i
        (Relative.variation (p i) (q i) (f i) (g i))‖ ≤ C*d^(7/4:ℝ)*detectorWeight D hN := by
  obtain ⟨η₁,hη₁,L₀,h₁⟩ := Interior.growing_expansion hν
  obtain ⟨η₂,hη₂,h₂⟩ := Relative.reduce_calibrated hν
  obtain ⟨C₀,hC₀,hdirect⟩ := h₁ 0
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,L₀,C₀,hC₀,?_⟩
  intro κ hκ m k hk d₀ hd₀ D₀ hD₀
  obtain ⟨H₁,hH₁,h₁⟩ := hdirect κ m
  obtain ⟨H₂,_,h₂⟩ := h₂ 0 C₀ hC₀ κ hκ m k hk d₀ hd₀ D₀ hD₀
  refine ⟨max (max H₁ H₂) (C₀+4),hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro H hH
  obtain ⟨δ,hδ,hδ',h₁⟩ := h₁ H ((le_max_left _ _).trans ((le_max_left _ _).trans hH))
  refine ⟨δ,hδ,hδ',?_⟩
  intro J a N hJ
  obtain ⟨C₁,hC₁,b₁,h₁⟩ := h₁ J a
  obtain ⟨C₂,hC₂,b₂,h₂⟩ := h₂ H ((le_max_right _ _).trans ((le_max_left _ _).trans hH)) J a hJ
  refine ⟨C₁*(1+(N:ℝ))^b₁+C₂*(1+(N:ℝ))^b₂,by positivity,?_⟩
  intro d hd hd'
  obtain ⟨t,_,ht,ht',h₃⟩ := h₁ d hd hd'
  obtain ⟨s,h,_,hlo,hhi,h₄⟩ := h₃ N
  have hlog : 0 ≤ 1-log d := by linarith only [Real.log_nonpos hd.le (hd'.trans hδ')]
  have hsize : t+2*N+4 ≤ s := by
    have hH' := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hH)
      (by positivity : 0 ≤ 1+(N:ℝ)+(1-log d))
    have hN := Nat.cast_nonneg (α := ℝ) N
    have ht₀ : (t:ℝ)+2*N+4 ≤ s := by
      linarith only [ht',hH',hlo,hN,hlog,hC₀,mul_nonneg hC₀.le hN]
    exact_mod_cast ht₀
  refine ⟨t,ht,ht',s,h,hsize,hlo,?_⟩
  intro A _ _ _ _ X _ _ K ε p q hc hκ' I f g ho hm hε hf hg D hN
  refine detector_error hc hκ' I.right D hN h f g fun x => ?_
  have hu := Real.HolderConjugate.conjExponent (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hx := point_moment (p 0) (q 0) hk x
  have hb (y) : |point x y| ≤ d^(-((0:ℕ):ℝ)) := by
    simp only [point,Nat.cast_zero,neg_zero,Real.rpow_zero]
    split_ifs <;> simp
  have hleft := h₄ hc hκ' I _ ho hm (hε.trans (min_le_left _ _)) (by omega)
    (by omega : k ≤ J) hu hx hb
  have hright := h₂ hd (hd'.trans hδ') h hlo hhi ht' hc hκ' I hf hg
    (hε.trans (min_le_right _ _)) _ hx hb
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hleft hright)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
