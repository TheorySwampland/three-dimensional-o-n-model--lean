module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Filter MeasureTheory Critical StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Separation.Transfer (Square)
open Recovery.Plane.Transport (tendsto_iff embedded)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

/-- Bounded lattice readings outside an intermediate box, with their
strong limits in one realization of the magnetic field. -/
structure Reading {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Ω) (G : Ξ → Field 2) (N : ℕ → ℕ) where
  value : ℕ → Observable
  bounded : ∀ n, IsBoundedObservable (value n)
  bound : ∃ M : ℝ, ∀ n σ, |value n σ| ≤ M
  outside : ∀ᶠ n in atTop, DependsOn (value n) (box (N n) : Set Site)ᶜ
  magnetic : Lp ℝ 2 μ.toMeasure
  strong : Square ρ (fun n => value n ∘ π n) (⇑magnetic ∘ G)

namespace Reading

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {N : ℕ → ℕ} {ι : Type} [Fintype ι]
    (hg : MeasurePreserving G ρ μ.toMeasure)
    (c : ι → ℝ) (v : ι → Reading ρ μ π G N)

private theorem sum_ae {Α : Type*} [MeasurableSpace Α] {m : Measure Α}
    (u : ι → Lp ℝ 2 m) {F : ι → Α → ℝ} (hu : ∀ i, ⇑(u i) =ᵐ[m] F i) :
    ⇑(∑ i, c i • u i) =ᵐ[m] (∑ i, fun σ => c i * F i σ) := by
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
  exact (Lp.coeFn_smul (c i) (u i)).trans ((hu i).mono fun σ hσ =>
    congrArg (c i * ·) hσ)

include hg in
theorem sum_strong :
    Square ρ (fun n => (∑ i, c i • (v i).value n) ∘ π n)
      (⇑(∑ i, c i • (v i).magnetic) ∘ G) := by
  let w (i : ι) (n : ℕ) := ((v i).strong.varying n).toLp _
  let P := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ G hg
  have hw (i : ι) (n : ℕ) : ⇑(w i n) =ᵐ[ρ] (v i).value n ∘ π n :=
    MemLp.coeFn_toLp _
  have hp (x : Lp ℝ 2 μ.toMeasure) : ⇑(P x) =ᵐ[ρ] ⇑x ∘ G :=
    Lp.coeFn_compMeasurePreserving x hg
  have hv (i : ι) : Tendsto (w i) atTop (𝓝 (P (v i).magnetic)) :=
    (tendsto_iff (hw i) (hp _)).mpr (v i).strong
  have h := tendsto_finsetSum Finset.univ fun i _ => (hv i).const_smul (c i)
  have he (n : ℕ) : ⇑(∑ i, c i • w i n) =ᵐ[ρ] (∑ i, c i • (v i).value n) ∘ π n := by
    refine (sum_ae c (fun i => w i n) (fun i => hw i n)).trans (.of_forall fun ξ => ?_)
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (tendsto_iff he (hp _)).mp
  simpa only [map_sum,map_smul] using h

/-- All coefficients in a signed test array are applied before taking
the conditional expectation at the middle wall. -/
def combine : Reading ρ μ π G N where
  value n := ∑ i, c i • (v i).value n
  bounded n := .finsetSum _ (fun i => ((v i).bounded n).smul (c i)) _
  bound := by
    choose M hM using fun i => (v i).bound
    refine ⟨∑ i, |c i| * M i,fun n σ => ?_⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM i n σ) (abs_nonneg _)
  outside := by
    filter_upwards [eventually_all.mpr fun i => (v i).outside] with n hs σ τ hστ
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hs i hστ)
  magnetic := ∑ i, c i • (v i).magnetic
  strong := sum_strong hg c v

theorem combine_pair (ν : ProbabilityMeasure Ω) {X : Observable}
    (hX : IsBoundedObservable X) (n : ℕ) :
    (∫ σ, X σ * (combine hg c v).value n σ ∂ν.toMeasure) =
      ∑ i, c i * ∫ σ, X σ * (v i).value n σ ∂ν.toMeasure := by
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    mul_left_comm (X _) (c _)]
  rw [integral_finsetSum _ (fun i _ =>
    ((hX.mul ((v i).bounded n)).integrable ν).const_mul (c i))]
  simp only [integral_const_mul]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
