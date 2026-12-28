module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-!
# The charge vector is a multiple of the opposite spin

A dilation of the exterior word changes the reading of the flux in the
same way as the reading of one central spin. The difference of the two
is an eigenvector at the magnetic dimension. It vanishes on even words
and on single spins, hence everywhere.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress Stress.Insertion
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open Stress.Insertion.Radial (Word UnitRadius energy energy_pos energy_eq size_scale flow_symm
  flow_vector inner_vector_ext vector_eq_state BoundedOrbit Eigen boundedOrbit)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {J : VectorWord} {Δ q t : ℝ}
  {a : Fin 2}

theorem eigen_of_scaling (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {χ : Radial.Space G Δ}
    (h : ∀ t (ht : UnitRadius t) (b : Word), energy Δ b.length t *
      ⟪χ, Radial.vector G Δ (ht.word b)⟫ = t ^ Δ * ⟪χ, Radial.vector G Δ b⟫) :
    Eigen G Δ Δ χ := by
  intro t ht
  apply inner_vector_ext
  intro b
  rw [flow_symm hc hb ht, flow_vector hc hb ht, real_inner_smul_left, ← h t ht b,
    vector_eq_state]
  exact real_inner_smul_right _ _ _

/-- The exterior positions expand while the word contracts. -/
theorem center_scale (ht : UnitRadius t) (b : Word) :
    center (ht.word b) = fun k => t⁻¹ • center b k + 0 := by
  funext k
  rw [add_zero]
  cases k using Fin.cases with
  | zero =>
    change (0 : Point 2) = t⁻¹ • 0
    rw [smul_zero]
  | succ k => exact Stress.Fusion.Infinity.inversion_smul ht.1 (b.point k)

private theorem weight_scale (ht : UnitRadius t) (b : Word) :
    (ht.word b).scale Δ = energy Δ b.length t ^ 2 * b.scale Δ := size_scale Δ ht.1 b.point

private theorem power_scale (ht : 0 < t) (n : ℕ) (Δ : ℝ) :
    (t⁻¹) ^ (-((n + 1 : ℕ) * Δ)) = energy Δ n t * t ^ Δ := by
  rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv, energy_eq Δ n ht, ← Real.rpow_add ht]
  congr 1
  push_cast
  ring

/-- Dilation law of the flux reading. -/
theorem reading_scale (hJ : IsVectorInsertion K Δ J) (a : Fin 2) (ht : UnitRadius t) (b : Word) :
    energy Δ b.length t * chargeReading J Δ a (ht.word b) = t ^ Δ * chargeReading J Δ a b := by
  have h₀ := ht.1
  have hhalf : 0 < t * (1 / 2) := by positivity
  have hle : t * (1 / 2) ≤ 1 := by linarith [ht.2]
  have hs : ∀ i (u : Point 2), radius u = 1 / 2 → wordCurrent J a (ht.word b) i (0 + u) =
      t ^ 2 * (energy Δ b.length t * t ^ Δ) * wordCurrent J a b i (0 + t • u) := by
    intro i u hu
    have hr : radius (t • u) = t * (1 / 2) := by rw [radius_smul h₀.le, hu]
    have hi : Function.Injective (Fin.cons (t • u) (center b) : Config 2 (b.length + 1 + 1)) :=
      (center_avoids b hhalf hle).cons_injective' (center_injective b) (by rw [sub_zero, hr])
    have hj := hJ.similarity _ (Fin.cons a b.label) i _ _ hi 0 t⁻¹ (inv_pos.mpr h₀)
    rw [inv_smul_smul₀ h₀.ne', add_zero, ← center_scale ht b] at hj
    have hp : (t⁻¹) ^ (-(2 + ((b.length + 1 : ℕ) : ℝ) * Δ)) =
        t ^ 2 * (energy Δ b.length t * t ^ Δ) := by
      rw [← power_scale h₀, neg_add, Real.rpow_add (inv_pos.mpr h₀), Real.inv_rpow h₀.le,
        Real.rpow_neg h₀.le, inv_inv, Real.rpow_ofNat]
    rw [zero_add, zero_add, ← hp]
    exact hj
  have hf := sphereFlux_similar (c' := 0) (c := 0) (by norm_num : (0 : ℝ) < 1 / 2) h₀ hs
  have hfree := (conserved_word hJ (center_injective b) (Fin.cons a b.label)).radius_free
    (center_injective b) (center_avoids b hhalf hle)
    (center_avoids b (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
    fun k => (center_inside b hhalf hle k).trans
      (center_inside b (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) k).symm
  change sphereFlux (wordCurrent J a b) 0 (t * (1 / 2)) = sphereFlux (wordCurrent J a b) 0 _ at hfree
  rw [chargeReading, chargeReading, hf, hfree, weight_scale ht]
  have h₁ := (energy_pos Δ b.length h₀).ne'
  have h₂ := (b.scale_pos Δ).ne'
  field_simp

/-- The radial reading of one central spin. -/
def spinReading (K : Kernel 2) (Δ : ℝ) (a : Fin 2) (b : Word) : ℝ :=
  (b.scale Δ)⁻¹ * K (b.length + 1) (Fin.cons a b.label) (center b)

theorem spinReading_scale (hK : Conformal K Δ) (a : Fin 2) (ht : UnitRadius t) (b : Word) :
    energy Δ b.length t * spinReading K Δ a (ht.word b) = t ^ Δ * spinReading K Δ a b := by
  have h₀ := ht.1
  have hs := (hK _ (Fin.cons a b.label) _ (center_injective b)).1 1 0 t⁻¹ (by simp)
    (inv_pos.mpr h₀)
  simp only [Matrix.one_mulVec] at hs
  rw [← center_scale ht b, neg_mul, power_scale h₀] at hs
  have hs' : K ((ht.word b).length + 1) (Fin.cons a (ht.word b).label) (center (ht.word b)) =
      energy Δ b.length t * t ^ Δ * K (b.length + 1) (Fin.cons a b.label) (center b) := hs
  rw [spinReading, spinReading, hs', weight_scale ht]
  have h₁ := (energy_pos Δ b.length h₀).ne'
  have h₂ := (b.scale_pos Δ).ne'
  field_simp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)}

theorem spinReading_state (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Fin 2) :
    ∃ ψ : Radial.Space (magneticExtension K) Δ,
      ∀ b, ⟪ψ, Radial.vector (magneticExtension K) Δ b⟫ = spinReading K Δ a b := by
  have hc := magneticExtension_conformal hν hS h
  refine ⟨WardFlux.magneticState hc a 0, fun b => ?_⟩
  rw [vector_eq_state, WardFlux.magneticState_inner hc a b.label (by simp [radius]) b.good]
  refine congrArg ((b.scale Δ)⁻¹ * ·) ?_
  have he := magneticExtension_spin K (b.length + 1) (Fin.cons a b.label)
  rw [Fin.comp_cons] at he
  exact congrFun he _

/-- The flux on every exterior word follows from the one-spin readings. -/
theorem reading_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsVectorInsertion K Δ J)
    (a a' : Fin 2) (m : ℝ)
    (h₁ : ∀ b : Word, b.length = 1 → chargeReading J Δ a b = m * spinReading K Δ a' b)
    (b : Word) : chargeReading J Δ a b = m * spinReading K Δ a' b := by
  obtain ⟨C, hC⟩ := reading_bound hJ a
  obtain ⟨χ, hχ⟩ := represent (G := magneticExtension K) (Δ := Δ) _ hC
  obtain ⟨ψ, hψ⟩ := spinReading_state hν hS h a'
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have hv (b : Word) : ⟪χ - m • ψ, Radial.vector (magneticExtension K) Δ b⟫ =
      chargeReading J Δ a b - m * spinReading K Δ a' b := by
    rw [inner_sub_left, real_inner_smul_left, hχ, hψ]
  have hz : χ - m • ψ = 0 := by
    refine Stress.Fusion.Odd.eigen_zero hν hS h (eigen_of_scaling hc hb fun t ht b => ?_) (fun b he => ?_)
      fun b h₂ => by rw [hv, h₁ b h₂, sub_self]
    · rw [hv, hv, mul_sub, mul_sub, reading_scale hJ a ht b, mul_left_comm,
        spinReading_scale h.primary a' ht b]
      ring
    · have hodd : Odd (b.length + 1) := he.add_one
      have hK : spinReading K Δ a' b = 0 := mul_eq_zero_of_right _
        (Color.kernel_odd h.internal h.reconstruction.1 h.separated _ hodd _ (center_injective b))
      have hA := center_avoids b (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hJ' : sphereFlux (wordCurrent J a b) 0 (1 / 2) = 0 := by
        rw [sphereFlux, OrderedPhase.Newton.angular]
        have hi (v : OrderedPhase.Newton.Sphere) : Current.Insertion.radialPart
            (wordCurrent J a b) 0 ((1 / 2 : ℝ) • (v : OrderedPhase.Newton.Space)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
          refine hJ.even _ _ i _ _ (hA.cons_injective' (center_injective b) ?_) hodd
          rw [zero_add, sub_zero]
          exact radius_ray v (by norm_num)
        simp only [hi, integral_zero, mul_zero, neg_zero]
      rw [hv, hK, chargeReading, hJ', mul_zero, mul_zero, sub_zero]
  have he := hv b
  rw [hz, inner_zero_left] at he
  exact (sub_eq_zero.mp he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
