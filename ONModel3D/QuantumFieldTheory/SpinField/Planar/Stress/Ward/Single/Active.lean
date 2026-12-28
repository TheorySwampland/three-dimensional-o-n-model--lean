module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Neutral

/-! The uniform shell bound for any neutral primary family of dimension
three. Odd magnetic words vanish by neutrality. Even words use the
marked-leg magnetic estimate in the radial pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry
open Critical.Interaction hiding radius
open Shear.Single (ordered ordered_spin splitting)
open Scaling NonGaussian Insertion.Wick QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {n j k : ℕ} {u x : Point 2} {y : Config 2 n} {A : Tensor}

open Insertion.Radial
open Multiple.Expansion (outerState measure_norm inverse_scale)
open Stress.Visible.Spin (Family)

variable {r : ℝ} {a : Fin n} {e : Equiv.Perm (Fin n)}
  {G : ScalarStressKernel 2 (Fin 2)} {v : Space G Δ}

theorem neutral_odd {l : Fin n → Fin 2} (hn : Mirror.Neutral v)
    (ho : Odd n) (hy : Function.Injective y) (hr : 0 < r)
    (hd : ∀ i, 1 < radius (magnify r (x,y) i)) :
    Multiple.Expansion.measure G Δ l r x y v = 0 := by
  have hv : Good (inversion ∘ magnify r (x,y)) :=
    (external l (magnify_injective (p := (x,y)) hr hy) hd).good
  rw [Multiple.Expansion.measure, innerSL_apply_apply, real_inner_smul_left,
    outerState, real_inner_smul_left, real_inner_comm, hn.odd l ho hv, mul_zero, mul_zero]

theorem measure_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (w : Config 2 m), Function.Injective w →
      G m (.inl ∘ l) w = K m l w)
    (hc : G.IsConformal (fun _ => Δ)) (hn : Mirror.Neutral v)
    (hr : 1 ≤ r) (l : Fin n → Fin 2) (ha : Nearest x y a) (he : Last e a)
    (hy : Function.Injective y) (hd : ∀ i, 2 ≤ r * radius (y i - x)) :
    |Multiple.Expansion.measure G Δ l r x y v| ≤
      ‖v‖ * r^3 * (magneticCount Δ n * magneticWeight Δ e y) := by
  have hr' := zero_lt_one.trans_le hr
  have hu := exterior hr' hd
  have hM := mul_nonneg (magneticCount_pos Δ n).le (magneticWeight_nonneg Δ e y)
  by_cases ho : Odd n
  · rw [neutral_odd hn ho hy hr' hu, abs_zero]
    exact mul_nonneg (by positivity) hM
  have hmag := magnetic_majorant hν hS h hG (by rw [Nat.odd_iff] at ho; omega)
    hr l ha he hy hd
  have hj := Real.sqrt_le_sqrt hmag
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq hM] at hj
  rw [← Real.norm_eq_abs]
  refine ((Multiple.Expansion.measure G Δ l r x y).le_opNorm _).trans ?_
  rw [measure_norm hc hr' l hy hu, ← inverse_scale hr', scale_eq hr',
    mul_assoc (r^3) ((r ^ Δ)^n) (Real.sqrt _)]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity))
    (norm_nonneg _)) (le_of_eq (by ring))

theorem evaluate_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {v : Space (magneticExtension K) Δ} (hv : Eigen (magneticExtension K) Δ 3 v)
    (hn : Mirror.Neutral v) (hr : 1 ≤ r) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) :
    |Mirror.evaluate (magneticExtension K) Δ l x y v| ≤
      ‖v‖ * r^3 * (magneticCount Δ n * magneticWeight Δ e y) := by
  have hm : ∀ m (f : Fin m → Fin 2) (w : Config 2 m), Function.Injective w →
      magneticExtension K m (.inl ∘ f) w = K m f w :=
    fun m f w _ => congrFun (magneticExtension_spin K m f) w
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h hm hc
  have hr' := zero_lt_one.trans_le hr
  rw [Mirror.evaluate_eq hc hb hv l (exterior_cons hy hd) hr' (exterior hr' hd)]
  exact measure_estimate hν hS h hm hc hn hr l ha he hy hd

theorem active_scaledBound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {T : Family (Primary (magneticExtension K) Δ 3)}
    (hn : ∀ a b, Mirror.Neutral (T a b).val) :
    ScaledBound (Mirror.active (magneticExtension K) Δ (Mirror.values T)) := by
  intro m j l i a b
  let Z := ‖(T a b).val‖
  let U := (1 + (m:ℝ) * width j ^ (-2*Δ))^m
  refine ⟨Z * 8 * (magneticCount Δ m * U), fun k hjk y hy u hu => ?_⟩
  let x := y i + width k • u
  obtain ⟨c, hnear⟩ := exists_nearest x y (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨e, he⟩ := exists_last c
  have hw := width_pos k
  have h₁ : width k ≤ 1 := by simpa [width] using width_antitone (Nat.zero_le k)
  have hr : 1 ≤ 2 / width k := (one_le_div hw).mpr (h₁.trans one_le_two)
  have hd := unit_separation (hy.mono hjk) i hu
  have hb := evaluate_estimate hν hS h (T a b).property.1 (hn a b) hr l hnear he hy.injective hd
  have hc := magneticCount_pos Δ m
  have hz : 0 ≤ Z := norm_nonneg _
  rw [scaledEntry, Mirror.active_entry, abs_mul, abs_of_pos (pow_pos hw 3)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  calc
    _ = Z * 8 * (magneticCount Δ m * magneticWeight Δ e y) := by
      unfold Z
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weight_bound (by linarith [h.lower]) hy _) hc.le) (by positivity)

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
