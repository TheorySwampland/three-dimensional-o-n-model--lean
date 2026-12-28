module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Silent

/-!
# Local Ward charge before calibration

The measured shear determines the charge for every choice of the
point-splitting coefficient. A zero shear kills every local charge,
even when the splitting has a nonzero prefactor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation Filter MeasureTheory QFTInfra.CFT
open Critical.Interaction hiding radius
open Shear.Single (ordered)
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B D : ℝ}
    {n : ℕ} {x : Point 2} {y : Config 2 n} {V : Point 2 → Point 2}
    {g : Point 2 → ℝ} {c : Fin n → ℝ}

/-- The derivative of the cutoff eliminates all contact values. -/
theorem localCharge_scale {G H : ScalarStressKernel 2 (Fin 2)} {q : ℝ}
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] (fun _ => c i))
    (hs : ∀ x, Function.Injective (Fin.cons x y) →
      ∀ a b, entry G l y a b x = q * entry H l y a b x) :
    localCharge G l y V g = q * localCharge H l y V g := by
  rw [localCharge, localCharge, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  by_cases hu : u ∈ Set.range y
  · obtain ⟨j,rfl⟩ := hu
    rw [(he j).fderiv_eq]
    simp
  have hi := Fin.cons_injective_iff.mpr ⟨hu,hy⟩
  simp only [current, hs u hi, mul_assoc, ← Finset.mul_sum]

theorem ordered_entry_scale (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hD : D ≠ 0)
    (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y)) (a b : Fin 3) :
    entry (ordered K Δ B) l y a b x = D / B * entry (ordered K Δ D) l y a b x := by
  have ht := fun d => Shear.Single.head_limit hν hS h d (.inl ∘ l) hx (Matrix.single a b 1)
  have hc : -(3*Δ) / (8*Real.pi*B) = D / B * (-(3*Δ) / (8*Real.pi*D)) := by
    by_cases hB : B = 0
    · simp [hB]
    field_simp
  rw [entry, entry, Shear.Single.ordered_head, Shear.Single.ordered_head]
  refine tendsto_nhds_unique (ht B) (((ht D).const_mul _).congr fun t => ?_)
  rw [splitStress, splitStress, hc]
  simp only [mul_assoc]

theorem localCharge_of_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 D)) (B : ℝ)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V)
    (hk : Killing V) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] (fun _ => c i)) :
    localCharge (ordered K Δ B) l y V g =
      D / B * ∑ i, c i * localAction Δ (K n l) y V i := by
  by_cases hD : D = 0
  · have hz := (tendsto_nhds_unique (Shear.square_tendsto hν hS h) hl).trans hD
    rw [hD, zero_div, zero_mul]
    refine (localCharge_scale (H := ordered K Δ B) (q := 0) l hy he ?_).trans (zero_mul _)
    intro u hu a b
    rw [zero_mul, entry, model_pair, value]
    exact Fixed.Gap.Silent.single_eq_zero hν hS h hz _ B l (p := (u,y)) hu
  rw [← localLaw hν hS h hD hl l hy hV hk hg hc he]
  exact localCharge_scale l hy he fun _ hu => ordered_entry_scale hν hS h B hD l hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
