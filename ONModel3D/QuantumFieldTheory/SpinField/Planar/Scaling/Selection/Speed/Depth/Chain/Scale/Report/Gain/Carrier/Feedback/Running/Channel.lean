module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Modulo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Portion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite response approximates the measured gap at any
permitted center. The same horizon and constants work for all centers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter Finset MeasureTheory NonGaussian Reference
open Selection.Meet.Reading (positive)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (row response response_eq weight_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming vector → detectorVector
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming weight → detectorWeight
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Interval)
open Spin.Sweep (History)
open Real (log)
open scoped Classical

universe u

theorem channel_response {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∃ C₀ > (0:ℝ),
    ∀ κ > (0:ℝ), ∀ m k : ℕ, 2 ≤ k → ∀ d > (0:ℝ), ∀ D > (0:ℝ),
    ∀ a₀ J a N : ℕ, 2*k ≤ J → ∀ S ≥ (0:ℝ),
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ y : ℝ, 0 < y → y ≤ δ →
    ∃ t : ℕ, 1-log y ≤ (t:ℝ) ∧ (t:ℝ) ≤ C₀*(1-log y) ∧
    ∃ s : ℕ, ∃ h : N ≤ s, t+2*N+4 ≤ s ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Type} [Fintype I]
      {K : Channel (width m) A} {ε : ℝ} {p q : ℕ → Letters A}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
      {j : ℕ} (_U : Interval ν hc κ ε L₀ t (2*J) a y p (fun i => q (j+i)))
      {f g : ℕ → ∀ r, Word A r → ℝ},
      (0:Site) ∉ K.cell → 0 < m → ε ≤ η → t ≤ j →
      Relative.Budget k d D t p f → Relative.Budget k d D t (fun i => q (j+i)) g →
      ∀ (H : History I q) (b : ℤ → I → ℝ),
      (∀ i < j+t, b ((i:ℤ)-j) = Couple.solve H.M H.b i) →
      let V := fun i => Relative.variation (p i) (q (j+i)) (f i) (g i)
      let Z := fun i => H.portion (fun i => positive (hq i) hκ) (j+i)
      let W := fun i => H.remainder (j+i)
      ∀ (hh : ∀ j, Homogeneous (q j)),
      (∀ i < t, Decays (q (j+i)) (2*k) d (y^(-(a₀:ℝ))) (V i) ∧
        Decays (q (j+i)) (2*k) d (y^(-(a₀:ℝ))) (Z i+W i) ∧
        Modulo (hh (j+i)) k 27 d (y^(-(a₀:ℝ))) (V i) (Z i+W i) ∧
        Decays (q (j+i)) (2*k) d (S*y^((3:ℝ)/2)) (W i)) →
      ∀ (E : Detector A X) (hN : E.sites ⊆ box N),
      ‖E.read (p 0) - E.read (q j) - response j (row hc hκ hq h E hN j t H.L) b‖ ≤
        C*y^((3:ℝ)/2)*detectorWeight E hN := by
  obtain ⟨η,hη,L,h₀,h₀',hr⟩ := detector_response.{u} hν
  obtain ⟨η',hη',L',hm⟩ := detector_modulo.{u} hν
  refine ⟨min η η',lt_min hη hη',max L L',h₀,h₀',?_⟩
  intro κ hκ m k hk d hd D hD a₀ J a N hJ S hS
  obtain ⟨C₂,hC₂,B,hB,hb⟩ := hm k hk d hd m N a₀ h₀ h₀'
  obtain ⟨A₀,hA₀,ha⟩ := hr κ hκ m k hk d hd D hD
  obtain ⟨δ,hδ,hδ',hu⟩ := ha (max A₀ B) (le_max_left _ _)
  obtain ⟨C₁,hC₁,hu⟩ := hu J a N hJ
  refine ⟨C₁+C₂*(S+1),by positivity,δ,hδ,?_⟩
  intro y hy hy'
  have hy₁ := hy'.trans hδ'
  obtain ⟨t,ht,ht',s,h,hs,hH,hv⟩ := hu y hy hy'
  refine ⟨t,ht,ht',s,h,hs,?_⟩
  intro A _ _ _ _ X _ _ I _ K ε p q hc hκ' hq j U f g ho hm' hε hj hp hg H b hsolve V Z W hh hrep E hN
  have h₁ := hv hc hκ' (interval_lower U (le_max_left _ _)) ho hm' (hε.trans (min_le_left _ _)) hp hg E hN
  have hbase : 0 ≤ 1+(N:ℝ)+(1-log y) := by
    linarith only [Real.log_nonpos hy.le hy₁,Nat.cast_nonneg (α := ℝ) N]
  have h₂ := hb hc hκ' (interval_lower U (le_max_right _ _)) E hN h ho hm'
    (hε.trans (min_le_right _ _)) hy hy₁ ht'
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hbase).trans hH)
    (mul_nonneg hS (Real.rpow_nonneg hy.le _)) (fun i => hh (j+i)) V Z W hrep
  have he : response j (row hc hκ' hq h E hN j t H.L) b =
      ∑ i ∈ range t, detectorVector hc hκ' U.right h E hN i (Z i) := by
    rw [response_eq _ _ _ _ _ _ _ _ _ hj]
    refine sum_congr rfl fun i hi => ?_
    refine congrArg (detectorVector hc hκ' U.right h E hN i) ?_
    have hi' := mem_range.mp hi
    refine sum_congr rfl fun l hl => ?_
    rw [hsolve l (by have := mem_range.mp hl; omega)]
  rw [he]
  let z := ∑ i ∈ range t, detectorVector hc hκ' U.right h E hN i (V i)
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg E hN)
  have hy₂ : y^2 ≤ y^((3:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by norm_num)
  have hy₃ : y^((7:ℝ)/4) ≤ y^((3:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hy₂ hC₂.le,mul_le_mul_of_nonneg_left hy₃ hC₁.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
