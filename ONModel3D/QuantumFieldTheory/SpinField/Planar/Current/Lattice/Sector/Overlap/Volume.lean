module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Moment

/-!
# Products of smeared overlaps in a free volume

Expand a power of the overlap in spin moments. In a finite free volume each
of them is at most the moment of the first component in the infinite state.
The square of a product is bounded by high powers of the single factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (M)
open Stress.Fixed.Construction.Displacement.Report.White.Price
open QFTInfra.Field.CorrelationFunction
open StatisticalMechanics (volumeLaw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {K r ρ m : ℕ} {c : Site}
    {Λ : Finset Site}

theorem smear_expand (P : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (r ρ : ℕ) (c : Site) (i : Fin 2) (n : ℕ) :
    (∫ σ, smear z r ρ c i σ ^ n ∂P.toMeasure) =
      ∑ w : Fin n → ↥(box ρ), ((z (mesh r)).val ^ 2 / (box ρ).card) ^ n *
        spinMoment P (fun _ => i) fun k => place c ((Reflection.slots n) k).2
          (w (Reflection.arg (Reflection.slots n) k)).val := by
  have h := Reflection.powers (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i) P
    (1 * ((z (mesh r)).val ^ 2 / (box ρ).card)) n
  rw [one_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he := smear_eq z r ρ c i 1 σ
  rw [one_mul, one_mul] at he
  exact congrArg (· ^ n) he.symm

/-- Moments in a free volume containing all the pairs. -/
theorem volume_le (hν : IsFreeBoundaryState betaChi ν) (i : Fin 2) (n : ℕ)
    (hΛ : ∀ b, ∀ v ∈ box ρ, place c b v ∈ Λ) :
    |∫ σ, smear z r ρ c i σ ^ n ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure| ≤
      ∫ σ, smear z r ρ c 0 σ ^ n ∂ν.toMeasure := by
  rw [smear_expand, smear_expand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hz : 0 < (z (mesh r)).val := (z (mesh r)).property
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (ContactGrid.spinMoment_volume_le hν (fun k => hΛ _ _ (w _).property) fun _ => i)
    (by positivity)

/-- The product of several smeared overlaps. -/
def smears (z : Spacing → Spacing) (r ρ : ℕ) (c : Fin m → Site) (i : Fin m → Fin 2) :
    Observable := ∏ k, smear z r ρ (c k) (i k)

theorem smears_apply (z : Spacing → Spacing) (r ρ : ℕ) (c : Fin m → Site) (i : Fin m → Fin 2)
    (σ : SpinConfiguration 2) : smears z r ρ c i σ = ∏ k, smear z r ρ (c k) (i k) σ :=
  Finset.prod_apply _ _ _

theorem smears_continuous (z : Spacing → Spacing) (r ρ : ℕ) (c : Fin m → Site)
    (i : Fin m → Fin 2) : Continuous (smears z r ρ c i) := by
  rw [show smears z r ρ c i = fun σ => ∏ k, smear z r ρ (c k) (i k) σ from
    funext (smears_apply z r ρ c i)]
  exact continuous_finsetProd _ fun k _ => smear_continuous z r ρ (c k) (i k)

theorem smears_invariant (z : Spacing → Spacing) (r ρ : ℕ) (c : Fin m → Site)
    (i : Fin m → Fin 2) : Invariant (smears z r ρ c i) :=
  Invariant.prod fun k _ => smear_invariant z r ρ (c k) (i k)

/-- The second moment of the product is bounded in every free volume which
contains the pairs, uniformly in the scale. -/
theorem smears_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M' W K' Δ) (hK : 2 ≤ K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ (ρ : ℕ) (c : Fin m → Site) (i : Fin m → Fin 2)
      (Λ : Finset Site), (∀ k, Placed K r ρ (c k)) → (∀ k b, ∀ v ∈ box ρ, place (c k) b v ∈ Λ) →
        (∫ σ, smears z r ρ c i σ ^ 2 ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤ C := by
  obtain ⟨C, hC, hc⟩ := window_moment hν hS h hK
  refine ⟨1 + m * C (2 * m), by have := hC (2 * m); positivity, ?_⟩
  filter_upwards [hc] with r hr ρ c i Λ hp hΛ
  let P := volumeLaw betaChi Λ 0 (exterior (N := 2) 0)
  have hI {F : Observable} (hF : Continuous F) : Integrable F P.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk (k : Fin m) : Continuous fun σ => smear z r ρ (c k) (i k) σ ^ (2 * m) :=
    (smear_continuous z r ρ (c k) (i k)).pow _
  have hs (σ : SpinConfiguration 2) : smears z r ρ c i σ ^ 2 ≤
      1 + ∑ k, smear z r ρ (c k) (i k) σ ^ (2 * m) := by
    rw [smears_apply, ← sq_abs]
    exact Stress.Fixed.Gap.Screen.Approximation.product_square le_rfl _
  have hsum : Continuous fun σ => ∑ k, smear z r ρ (c k) (i k) σ ^ (2 * m) :=
    continuous_finsetSum _ fun k _ => hk k
  have ht : Integrable (fun σ => 1 + ∑ k, smear z r ρ (c k) (i k) σ ^ (2 * m)) P.toMeasure :=
    hI (continuous_const.add hsum)
  refine (integral_mono (hI ((smears_continuous z r ρ c i).pow 2)) ht hs).trans ?_
  rw [integral_add (integrable_const 1) (hI hsum), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun k _ => hI (hk k)]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun k _ => (le_abs_self _).trans
    ((volume_le hν (i k) (2 * m) (hΛ k)).trans (hr ρ (c k) 0 (hp k) (2 * m)))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
