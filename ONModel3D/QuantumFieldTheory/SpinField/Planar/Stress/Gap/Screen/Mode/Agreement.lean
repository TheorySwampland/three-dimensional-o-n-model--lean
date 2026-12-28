module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Count

/-!
# Uniform comparison for tables with bounded degree and coefficients
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

def Agreement (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (K : Kernel 2) (Δ : ℝ) (T : Hilbert K Δ →L[ℝ] Hilbert K Δ)
    (F G : Point 2 → Point 2) (φ ψ : Point 2 → ℝ)
    (f g : ℕ → Site → Site) (w v : ℕ → Site → ℝ) (δ ρ : ℝ) : Prop :=
  ∀ m k (l : Fin m → Fin 2) (q : Fin k → Fin 2) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop,
    ∀ x : Fin m → ↥(shell (n j)), Spaced δ x →
    ∀ y : Fin k → ↥(shell (n j)), Spaced ρ y →
    |defect ν T (column z (f j) (w j) l x) (point K Δ F φ l (locate (n j) x))
      (column z (g j) (v j) q y) (point K Δ G ψ q (locate (n j) y))| ≤ ε

variable {T : Hilbert K Δ →L[ℝ] Hilbert K Δ} {f g : ℕ → Site → Site}
    {w v : ℕ → Site → ℝ} {L : ℝ}

open Approximation (mass mass_pos)

theorem coefficient_le (hr : 0 < r) (hC : 0 < C) (hL : 0 < L)
    (hu : (Report.unit ν r)⁻¹ ≤ L * Report.scale z r) (P : Monomial r)
    (hp : P.Bound ν d C) (Y : Finset (Fin P.degree → ↥(shell r))) :
    (∑ x ∈ Y, |coefficient z P x|) ≤ mass C L d := by
  have hz : 0 < (z (mesh r)).val ^ P.degree := pow_pos (z _).property _
  have he : (z (mesh r)).val ^ P.degree * |((z (mesh r)).val ^ P.degree)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hz), mul_inv_cancel₀ hz.ne']
  unfold coefficient
  simp only [div_eq_mul_inv]
  refine (Finset.sum_le_sum (s := Y) fun x _ =>
    Approximation.weighted_error hC hL hu (Approximation.weights_le P hp x) he).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (Approximation.count_tuples hr Y) (by positivity)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one)
    _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hp.degree)

theorem sum_coeff {P : Poly r} (hP : P.Bound ν d C) (hC : 0 < C) :
    ∑ i, |P.coeff i| ≤ (d:ℝ)*C := by
  refine (Finset.sum_le_sum (fun i _ => hP.coeff i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP.size) hC.le

theorem Agreement.rows (ha : Agreement ν z n K Δ T F G φ ψ f g w v δ ρ)
    (hn : Tendsto n atTop atTop)
    (hu : ∀ᶠ r in atTop, (Report.unit ν r)⁻¹ ≤ L * Report.scale z r)
    (d : ℕ) (hC : 0 < C) (hL : 0 < L) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ P Q : Monomial (n j), P.Bound ν d C → Q.Bound ν d C →
      |defect ν T (P.trimMapEval δ (f j) (w j)) (row K Δ F φ z δ P)
        (Q.trimMapEval ρ (g j) (v j)) (row K Δ G ψ z ρ Q)| ≤
        mass C L d * (mass C L d * ε) := by
  have hh : ∀ᶠ j in atTop, ∀ m ∈ Set.Iic d, ∀ k ∈ Set.Iic d,
      ∀ (l : Fin m → Fin 2) (q : Fin k → Fin 2),
      ∀ x : Fin m → ↥(shell (n j)), Spaced δ x →
      ∀ y : Fin k → ↥(shell (n j)), Spaced ρ y →
      |defect ν T (column z (f j) (w j) l x) (point K Δ F φ l (locate (n j) x))
        (column z (g j) (v j) q y) (point K Δ G ψ q (locate (n j) y))| ≤ ε := by
    refine (eventually_all_finite (Set.finite_Iic d)).mpr fun m _ =>
      (eventually_all_finite (Set.finite_Iic d)).mpr fun k _ =>
      eventually_all.mpr fun l => eventually_all.mpr fun q => ha m k l q ε he
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hn.eventually hu, hh]
    with j hr h₁ h₂ P Q hP hQ
  rw [trimMap_eq z, trimMap_eq z]
  exact defect_both
    (coefficient_le hr hC hL h₁ P hP (Finset.univ.filter (Spaced δ)))
    (coefficient_le hr hC hL h₁ Q hQ (Finset.univ.filter (Spaced ρ))) he.le
    (column_continuous z (f j) (w j) P.color)
    (column_continuous z (g j) (v j) Q.color)
    (fun x hx y hy => h₂ _ hP.degree _ hQ.degree P.color Q.color x
      (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2)

theorem Agreement.tables (ha : Agreement ν z n K Δ T F G φ ψ f g w v δ ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ P Q : Poly (n j), P.Bound ν d C → Q.Bound ν d C →
      |defect ν T (P.trimMapEval δ (f j) (w j)) (table K Δ F φ z δ P)
        (Q.trimMapEval ρ (g j) (v j)) (table K Δ G ψ z ρ Q)| ≤ ε := by
  obtain ⟨L,hL,hu⟩ := Approximation.unit_comparison hν hS h
  let A := mass C L d
  have hA := mass_pos hC hL d
  let e := ε / (((d:ℝ)*C)^2 * A^2 + 1)
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [ha.rows hn hu d hC hL he'] with j hj P Q hP hQ
  refine le_trans (defect_both (T := T) (ν := ν)
    (w := fun i => row K Δ F φ z δ (P.term i)) (v := fun i => row K Δ G ψ z ρ (Q.term i))
    (sum_coeff hP hC) (sum_coeff hQ hC)
    (show 0 ≤ mass C L d * (mass C L d * e) by positivity)
    (fun i => (P.term i).continuous_trimMapEval δ (f j) (w j))
    (fun i => (Q.term i).continuous_trimMapEval ρ (g j) (v j))
    (fun i _ k _ => hj _ _ (hP.term i) (hQ.term k))) ?_
  have hx : (((d:ℝ)*C)^2 * A^2 + 1) * e = ε :=
    mul_div_cancel₀ _ (by positivity)
  change (d:ℝ) * C * (d * C * (A * (A * e))) ≤ ε
  linarith only [he', hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
