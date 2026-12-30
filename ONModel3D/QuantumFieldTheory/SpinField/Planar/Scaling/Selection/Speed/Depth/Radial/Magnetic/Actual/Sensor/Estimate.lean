module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The feedback estimate applies to every box indicator. Summing the
finite test with its detector weights preserves the temporal rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset MeasureTheory Reference
open Meet.Reading (positive Hilbert record project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (mixtureMoment)
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier (canon energy Decays layer_size)
open scoped Classical Topology
open NonGaussian Real
open Chain.Scale.Report.Gain.Carrier.Feedback (energy_bound)

theorem point_moment {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : Letters A) {N k : ℕ} (hk : 2 ≤ k) (x : Word A N) :
    mixtureMoment (record p q (box N)) (conjExponent (k:ℝ)) (point x) ≤ 1 := by
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp := (Real.HolderConjugate.conjExponent hk').symm.ne_zero
  change ∑ y : Word A N, (entries p (box N) y + entries q (box N) y) / 2 *
    |point x y| ^ conjExponent (k:ℝ) ≤ 1
  rw [sum_eq_single x]
  · rw [point,ite_eq_left rfl,abs_one,Real.one_rpow,mul_one]
    have hp₁ : entries p (box N) x ≤ 1 := measureReal_le_one
    have hq₁ : entries q (box N) x ≤ 1 := measureReal_le_one
    linarith only [hp₁,hq₁]
  · intro y _ hy
    rw [point,ite_eq_right hy,abs_zero,Real.zero_rpow hp,mul_zero]
  · exact fun h => (h (mem_univ x)).elim

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L₀ k m : ℕ)
    (ω d C : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {N s T b a j : ℕ} {U : Channel (width m) A} {κ ε δ B : ℝ} {p q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ T b a δ p q)
    (hs : N ≤ s), (0:Site) ∉ U.cell → 0 < m → ε ≤ η → j < T → 2*N ≤ s → j ≤ s → 4 ≤ s →
    Homogeneous (q j) → ∀ w : (∀ r, Word A r → ℝ), Decays (q j) (2*k) d B w →
      ∀ x : Word A N, |scalar hc hκ I.right hs (point x) j w| ≤ C * (1+(N:ℝ))^4 * exp (-(ω*j)) * B

theorem estimate {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ ω > (0:ℝ), ∀ m : ℕ, ∀ d > (0:ℝ),
      ∃ C > (0:ℝ), Estimate ν η L₀ k m ω d C := by
  obtain ⟨η,hη,L₀,h⟩ := energy_bound hν
  refine ⟨η,hη,L₀,fun k hk => ?_⟩
  obtain ⟨ω,hω,h⟩ := h k hk
  refine ⟨ω,hω,fun m d hd => ?_⟩
  obtain ⟨C,hC,h⟩ := h m
  obtain ⟨P,hP,hp⟩ := Decays.weighted hd
  refine ⟨C*P,mul_pos hC hP,?_⟩
  intro A _ _ _ _ N s T b a j U κ ε δ B p q hc hκ I hs hu hm hε hj hn hj' hs' hq w hw x
  have he := h hc hκ I hs (point x) hu hm hε hj hn hj' hs'
    (point_moment (p 0) (q 0) hk x) hq w
  exact he.trans ((mul_le_mul_of_nonneg_left (hp hw _) (by positivity)).trans_eq (by ring))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ω d C : ℝ} {L₀ k m : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {N s T b a j : ℕ} {U : Channel (width m) A} {κ ε δ B : ℝ} {p q : ℕ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (hN : D.sites ⊆ box N)

def weight : ℝ := ∑ x : Word A N, ‖D.test (project hN x)‖

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [NormedSpace ℝ X] in
theorem weight_nonneg : 0 ≤ weight D hN := sum_nonneg fun _ _ => norm_nonneg _

theorem Estimate.vector_bound (h : Estimate ν η L₀ k m ω d C)
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ T b a δ p q)
    (hs : N ≤ s) (hu : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hj : j < T)
    (hn : 2*N ≤ s) (hj' : j ≤ s) (hs' : 4 ≤ s) (hq : Homogeneous (q j))
    {w : ∀ r, Word A r → ℝ} (hw : Decays (q j) (2*k) d B w) :
    ‖vector hc hκ I.right hs D hN j w‖ ≤
      C * (1+(N:ℝ))^4 * exp (-(ω*j)) * B * weight D hN := by
  rw [vector,LinearMap.sum_apply,weight,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [LinearMap.smulRight_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h hc hκ I hs hu hm hε hj hn hj' hs' hq w hw x) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
