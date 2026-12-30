module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Modulo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Portion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the homogeneous low columns through an arbitrary signed
solution with a small defect. The direct portions of the kernel and
all translation differences are discharged on the same panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History)

universe u

theorem estimate {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ ω > (0:ℝ),
    ∀ d > (0:ℝ), ∀ m a N a₀ : ℕ, ∀ C₀ > (0:ℝ), ∀ S ≥ (0:ℝ), ∀ R > (0:ℝ),
    ∃ C > (0:ℝ), ∃ H₀ ≥ (1:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Type} [Fintype I]
      {K : Channel (width m) A} {ε : ℝ} {p q : ℕ → Letters A} {κ δ y B : ℝ}
      {j t s b c : ℕ} (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
      (_U : Interval ν hc κ ε L₀ t b c δ p (fun i => q (j+i)))
      (hs : N ≤ s), (0:Site) ∉ K.cell → 0 < m → ε ≤ η → 0 < y → y ≤ 1 →
      (t:ℝ) ≤ C₀*(1-log y) → t ≤ j → t ≤ s → 4 ≤ s → exp t ≤ 1+(s:ℝ) →
      H₀*(1+(N:ℝ)+(1-log y)) ≤ s →
      ∀ (H : History I q) (u : ℤ → I → ℝ),
      (∀ i < j+t, u ((i:ℤ)-j) = Couple.solve H.M H.b i) →
      ∀ (hh : ∀ i, Homogeneous (q i)) (V : ℕ → ∀ l, Word A l → ℝ) (F : ℕ → Reverse.Row A s),
      0 ≤ B → B*exp (-(ω*t)) ≤ R*y^((3:ℝ)/2) →
      Reverse.Cost (q (j+t)) k a B (F (j+t)) →
      (∀ i < t, Reverse.Cost (q (j+i)) k a (R*y^((3:ℝ)/2)) (defect hc hκ hq F V (j+i))) →
      let Z := fun i => H.portion (fun i => positive (hq i) hκ) (j+i)
      let W := fun i => H.remainder (j+i)
      (∀ i < t, Decays (q (j+i)) (2*k) d (y^(-(a₀:ℝ))) (V (j+i)) ∧
        Decays (q (j+i)) (2*k) d (y^(-(a₀:ℝ))) (Z i+W i) ∧
        Feedback.Modulo (hh (j+i)) k 27 d (y^(-(a₀:ℝ))) (V (j+i)) (Z i+W i) ∧
        Decays (q (j+i)) (2*k) d (S*y^((3:ℝ)/2)) (W i)) →
      ∀ (D : Detector A X) (hN : D.sites ⊆ box N),
      ‖center D hN hs (F j) - Sensor.response j (Sensor.row hc hκ hq hs D hN j t H.L) u‖ ≤
        C*y^((3:ℝ)/2)*Sensor.weight D hN := by
  obtain ⟨η₁,hη₁,L₁,h⟩ := detector.{u} hν
  obtain ⟨η₂,hη₂,L₂,hmod⟩ := Feedback.detector_modulo.{u} hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,max L₁ L₂,fun k hk => ?_⟩
  obtain ⟨ω,hω,h⟩ := h k hk
  refine ⟨ω,hω,fun d hd m a N a₀ C₀ hC₀ S hS R hR => ?_⟩
  obtain ⟨C₁,hC₁,h⟩ := h a N
  obtain ⟨C₂,hC₂,H₀,hH₀,hmod⟩ := hmod k hk d hd m N a₀ C₀ hC₀
  refine ⟨C₁*R+C₂*(S+1),by positivity,H₀,hH₀,?_⟩
  intro A _ _ _ _ X _ _ I _ K ε p q κ δ y B j t s b c hc hκ hq U hs ho hm hε hy hy' ht htj hts
    h4 he hbase H u hu hh V F hB hb hF hdef Z W hrep D hN
  let G := fun i => V (j+i)
  have h₁ := h hc hκ (Feedback.interval_lower U (le_max_left _ _)) D hN hs ho hm
    (hε.trans (min_le_left _ _)) hts h4 he (F := fun i => F (j+i)) (V := G)
    hB (by positivity) hb hF hdef
  have h₂ := hmod hc hκ (Feedback.interval_lower U (le_max_right _ _)) D hN hs ho hm
    (hε.trans (min_le_right _ _)) hy hy' ht hbase
    (mul_nonneg hS (Real.rpow_nonneg hy.le _)) (fun i => hh (j+i)) G Z W hrep
  have heq : Sensor.response j (Sensor.row hc hκ hq hs D hN j t H.L) u =
      ∑ i ∈ range t, Sensor.vector hc hκ U.right hs D hN i (Z i) := by
    rw [Sensor.response_eq _ _ _ _ _ _ _ _ _ htj]
    refine sum_congr rfl fun i hi => ?_
    refine congrArg (Sensor.vector hc hκ U.right hs D hN i) ?_
    have hi' := mem_range.mp hi
    refine sum_congr rfl fun l hl => ?_
    rw [hu l (by have := mem_range.mp hl; omega)]
  rw [heq]
  let z := ∑ i ∈ range t, Sensor.vector hc hκ U.right hs D hN i (G i)
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Sensor.weight_nonneg D hN)
  have hy₂ : y^2 ≤ y^((3:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy' (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hy₂ hC₂.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
