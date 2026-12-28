module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.TwoPoint

/-!
# Every conformal mixed kernel gives a vector insertion

The bound next to one spin follows from reflection positivity. The
two-spin coefficient is the conformal amplitude. For a kernel obtained
by point splitting it is the unit charge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction Stress
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory
open Stress.Geometry Matrix SeparatedKernel Stress.Insertion
open Stress.Conservation (frame)
open Current.Insertion (turn exchange)
open Stress.Insertion.Radial (Word axisTime chart shift_ne shift_sq)
open scoped ContDiff RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {G : Mixed} {K : Kernel 2} {Δ B r : ℝ}
  {n : ℕ} {x : Config 2 n} {c u : Point 2}

/-- Spin words have the same Gram form in both half-space pairings. -/
theorem spinWord_pairing (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) (a b : Word) :
    mirrored G (spinWord a) (spinWord b) =
      a.poleScale Δ * b.poleScale Δ * Radial.kernel (magneticExtension K) Δ a b := by
  rw [Radial.kernel, ite_eq_left hc, ← Radial.chart_pairing hc]
  have hl : Fin.append (ScalarCurrentKernel.transform frame ∘ spin ∘ a.label) (spin ∘ b.label) =
      spin ∘ Fin.append a.label b.label := by
    funext k
    cases k using Fin.addCases <;> simp [ScalarCurrentKernel.transform, spin]
  have h₁ : mirrored G (spinWord a) (spinWord b) = K (a.length + b.length)
      (Fin.append a.label b.label) (Fin.append (frame.mulVec ∘ chart ∘ a.point)
        (chart ∘ b.point)) := by
    refine Eq.trans ?_ (hG _ (Fin.append a.label b.label) _
      (mirrored_distinct (spinWord a) (spinWord b)))
    exact congrArg (fun l => G (a.length + b.length) l (Fin.append (frame.mulVec ∘ chart ∘ a.point)
      (chart ∘ b.point))) hl
  have h₂ : ScalarStressKernel.reflectedPairing (magneticExtension K) a.positive b.positive =
      magneticExtension K (a.length + b.length) (.inl ∘ Fin.append a.label b.label)
        (Fin.append (frame.mulVec ∘ chart ∘ a.point) (chart ∘ b.point)) := by
    refine congrArg (fun l => magneticExtension K (a.length + b.length) l
      (Fin.append (frame.mulVec ∘ chart ∘ a.point) (chart ∘ b.point))) ?_
    exact (Radial.map_append (Sum.inl : Fin 2 → Fin 2 ⊕ Tensor) a.label b.label).symm
  rw [h₁, h₂]
  exact (congrFun (magneticExtension_spin K _ _) _).symm

private def pairValue (G : Mixed) (a : Fin 2) (j : Fin 3) (u : Point 2) : ℝ :=
  G (2 + 2) (Fin.append (ScalarCurrentKernel.transform frame ∘ ![vector j, spin a])
    ![vector j, spin a]) (Fin.append (frame.mulVec ∘ ![chart u, chart 0]) ![chart u, chart 0])

private theorem pairValue_bounded (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (a : Fin 2) (j : Fin 3) : ∃ C, ∀ u, radius u = 1 / 2 → pairValue G a j u ≤ C := by
  have hs : IsCompact {u : Point 2 | radius u = 1 / 2} := by
    refine (isCompact_closedBall (0 : Point 2) (1 / 2)).of_isClosed_subset
      (isClosed_eq continuous_radius continuous_const) fun q hq => ?_
    rw [mem_closedBall_zero_iff]
    exact (Current.Insertion.radius_ge q).trans (le_of_eq hq)
  have hch : ContinuousOn chart {u : Point 2 | radius u = 1 / 2} := fun u hu =>
    (((Radial.inv_continuousAt (shift_ne (by rw [show radius u = 1 / 2 from hu]; norm_num))).comp
      (f := fun u : Point 2 => u + axisTime) (by fun_prop)).sub
        continuousAt_const).continuousWithinAt
  have hq : ContinuousOn (fun u : Point 2 => (![chart u, chart 0] : Config 2 2))
      {u | radius u = 1 / 2} := by
    refine continuousOn_pi.mpr fun k => ?_
    fin_cases k
    · exact hch
    · exact continuousOn_const
  have hp : ContinuousOn (fun u : Point 2 => (Fin.append (frame.mulVec ∘ ![chart u, chart 0])
      ![chart u, chart 0] : Config 2 (2 + 2))) {u | radius u = 1 / 2} := by
    refine continuousOn_pi.mpr fun k => ?_
    cases k using Fin.addCases with
    | left k =>
      simp only [Fin.append_left, Function.comp_apply]
      exact (continuous_const.matrix_mulVec continuous_id).comp_continuousOn
        ((continuous_apply k).comp_continuousOn hq)
    | right k =>
      simp only [Fin.append_right]
      exact (continuous_apply k).comp_continuousOn hq
  have hcont : ContinuousOn (pairValue G a j) {u | radius u = 1 / 2} :=
    (hc.correlations.smooth _ _).continuousOn.comp hp fun u hu =>
      mirrored_distinct (innerWord a j hu) (innerWord a j hu)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hcont
  exact ⟨C, fun u hu => (le_abs_self _).trans (hC u hu)⟩

private theorem pole_lower (hu : radius u = 1 / 2) : 1 / 2 ≤ radius (u + axisTime) := by
  have h := shift_sq u
  have h₀ : |u 0| ≤ 1 / 2 := (norm_le_pi_norm u 0).trans
    ((Current.Insertion.radius_ge u).trans hu.le)
  have h₁ := (abs_le.mp h₀).1
  rw [hu] at h
  have hn : 0 ≤ radius (u + axisTime) := Real.sqrt_nonneg _
  nlinarith

/-- Reflection positivity supplies the bound of a vector insertion. -/
theorem mixed_bounded (hK : (magneticExtension K).IsConformal (fun _ => Δ))
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) :
    ∃ C : ℝ, ∀ (a : Fin 2) (i : Fin 3) (u : Point 2), radius u = 1 / 2 →
      ∀ f : Word →₀ ℝ, |f.sum fun b c => c * exterior (flowWord G) Δ a i u b| ≤
        C * ‖Radial.lift (magneticExtension K) Δ f‖ := by
  choose D hD using fun a j => pairValue_bounded hc a j
  let T := ∑ a, ∑ j, Real.sqrt (D a j)
  have hT (a : Fin 2) : ∑ j, Real.sqrt (D a j) ≤ T :=
    Finset.single_le_sum (f := fun a => ∑ j, Real.sqrt (D a j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ a)
  refine ⟨16 * T, fun a i u hu f => ?_⟩
  let N := ‖Radial.lift (magneticExtension K) Δ f‖
  let R := (QFTInfra.CFT.reflection (u + axisTime)).mulVec (axis i)
  let e (b : f.support) : ℝ := f b * (b.val.poleScale Δ)⁻¹
  have hs (F : Word → ℝ) : (∑ b : f.support, F b.val) = ∑ b ∈ f.support, F b :=
    Finset.sum_coe_sort f.support F
  have hN : (∑ b, ∑ b', e b * e b' * mirrored G (spinWord b.val) (spinWord b'.val)) = N ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Radial.inner_lift]
    change _ = ∑ b ∈ f.support, ∑ b' ∈ f.support,
      f b * f b' * Radial.kernel (magneticExtension K) Δ b b'
    rw [← hs fun b => ∑ b' ∈ f.support, f b * f b' * Radial.kernel (magneticExtension K) Δ b b']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hs fun b' => f b.val * f b' * Radial.kernel (magneticExtension K) Δ b.val b']
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [spinWord_pairing hK hG]
    have h₁ := (b.val.poleScale_pos Δ).ne'
    have h₂ := (b'.val.poleScale_pos Δ).ne'
    simp only [e]
    field_simp
  have hj (j : Fin 3) : |∑ b, e b * mirrored G (spinWord b.val) (innerWord a j hu)| ≤
      N * Real.sqrt (D a j) := by
    have hs := mirrored_sq_le hc (fun b : f.support => spinWord b.val) e (innerWord a j hu)
    rw [hN] at hs
    have hd : mirrored G (innerWord a j hu) (innerWord a j hu) ≤ D a j := hD a j u hu
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg N))
    refine (Real.abs_le_sqrt hs').trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq (norm_nonneg _)]
  have hR (j : Fin 3) : |R j| ≤ 1 := by
    have h₁ := (norm_le_pi_norm R j).trans (Current.Insertion.radius_ge R)
    have hp : u + axisTime ≠ 0 := shift_ne (by rw [hu]; norm_num)
    have h₂ : radius R = radius (axis i : Point 2) :=
      radius_mulVec (Stress.Geometry.reflection_orthogonal hp) _
    have h₃ : radius (axis i : Point 2) = 1 := by simp [axis, radius, Pi.single_apply]
    rw [h₂, h₃] at h₁
    exact h₁
  have he : radius (u + axisTime) ^ 4 * (f.sum fun b c => c * exterior (flowWord G) Δ a i u b) =
      ∑ j, R j * ∑ b, e b * mirrored G (spinWord b.val) (innerWord a j hu) := by
    rw [Finsupp.sum, ← hs fun b => f b * exterior (flowWord G) Δ a i u b, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := exterior_chart hc a i hu b.val
    rw [mul_left_comm, ← hb, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [e, R]; ring
  have hlow := pole_lower hu
  have hp : (1 / 16 : ℝ) ≤ radius (u + axisTime) ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlow 4)
  have hsum : |∑ j, R j * ∑ b, e b * mirrored G (spinWord b.val) (innerWord a j hu)| ≤ T * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
      ((Finset.mul_sum _ _ _).symm.le.trans ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_right (hT a) (norm_nonneg _)))))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hR j)).trans (hj j)
  rw [← he, abs_mul, abs_of_nonneg (by positivity)] at hsum
  have h₀ := abs_nonneg (f.sum fun b c => c * exterior (flowWord G) Δ a i u b)
  change _ ≤ 16 * T * N
  nlinarith [mul_le_mul_of_nonneg_right hp h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
