module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Rest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Ward identity with resting words passes to the limit tensor. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization future)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves work resting strain_continuous)
open scoped Topology Matrix ComplexInnerProductSpace

/-- The strain of a stream contracted with pairings. -/
private def pull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : Potential)
    (T : Point 2 → Fin 3 → Fin 3 → E) (y : E) (x : Point 2) : ℂ :=
  ∑ i, ∑ j, strain (velocity P) x i j • ⟪T x i j,y⟫

private theorem pull_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) {O : Set (Point 2)} (hO : places P ⊆ O)
    {T : Point 2 → Fin 3 → Fin 3 → E} (hT : ∀ i j, ContinuousOn (fun x => T x i j) O) (y : E) :
    Integrable (pull P T y) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_places (places_compact hP) hO (strain_continuous P i j)
      (fun _ hx => strain_places hP hx i j) ((hT i j).inner continuousOn_const)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

private theorem pull_wave (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hC : ∀ x ∈ places P, τ < x 0) {ε : Spacing}
    (hε : ε.val^η ≤ d*τ) {X : Space Q} (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
    (∫ x, pull P (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε)
      (place r hν hS ha hl hn hu (nested_le U hV) ht he X) x) =
      ((work (reflected P) fun x i j => ∫ ω, entry Q W Y k hk (depth A ε.val) ε x i j ω * X ω
        ∂Q.toMeasure : ℝ) : ℂ) := by
  rw [work,← integral_flip (fun x => ∑ i, ∑ j, strain (velocity (reflected P)) x i j *
    ∫ ω, entry Q W Y k hk (depth A ε.val) ε x i j ω * X ω ∂Q.toMeasure),← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [pull,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [strain_reflected]
  by_cases hx : x ∈ places P
  · rw [wave_word r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε (hC x hx).le i j hX,
      Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    ring
  · rw [strain_places hP hx,zero_smul,mul_zero,zero_mul,Complex.ofReal_zero]

/-- The strain of a stream in the future against the limit tensor is
orthogonal to every word of smeared fields with disjoint supports. -/
theorem stress_rest (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {α κ : ℝ} (hg : 4 ≤ (k:ℝ)) (hq : Parameters α κ) (hA : 1 < A)
    (hM : Moves hν W Y k α κ A) {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    (hPf : places P ⊆ future) {m : ℕ} (l : Fin m → Fin 2) {f : Fin m → RealTest}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hs : ∀ i, tsupport ⇑(f i) ⊆ future)
    (hdis : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) {X : Space Q}
    (hX : ⇑X =ᵐ[Q.toMeasure] fun ω => ∏ i, ω (componentTest (l i) (f i)))
    (hXf : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
    (∫ x, ∑ i, ∑ j, strain (velocity P) x i j •
      ⟪stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A x i j,
        place r hν hS ha hl hn hu (nested_le U hV) ht he X⟫) = 0 := by
  let y := place r hν hS ha hl hn hu (nested_le U hV) ht he X
  let T := stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A
  let F (ε : Spacing) := wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε
  change (∫ x, pull P T y x) = 0
  obtain ⟨τ,hτ,hτ₁,hC⟩ := exists_time (places_compact hP) hPf
  have hsep : ∀ r i j, Disjoint (tsupport ⇑(f r)) (tsupport ⇑(reflected P i j)) := by
    intro r i j
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h₁ : 0 < x 0 := hs r hx
    have h₂ := hC _ (Set.mem_iUnion₂.mpr ⟨i,j,reflected_places hx'⟩)
    rw [timeFlip_point,Collision.Mirror.point_apply,ite_eq_left rfl] at h₂
    linarith only [h₁,h₂,hτ]
  obtain ⟨δ,D,hδ,hD,hw⟩ := resting hν hS hp hk hg hq hA hM hn' hl' hQ l hf hdis (reflected_compact hP) hsep
  have hw' : ∀ᶠ ε in widths, ‖∫ x, pull P (F ε) y x‖ ≤ D * ε.val^δ := by
    filter_upwards [tendsto_comap.eventually hw,widths_small K.rate (mul_pos K.room hτ)] with ε h₁ h₂
    rw [pull_wave r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hP hτ hτ₁ hC h₂ hXf,Complex.norm_real,
      Real.norm_eq_abs]
    refine le_trans (le_of_eq (congrArg (fun T => |work (reflected P) T|) ?_)) (h₁ ε rfl)
    funext x i j
    exact integral_congr_ae (hX.mono fun ω h => by dsimp only; rw [h])
  have hz₀ : Tendsto (fun ε => ∫ x, pull P (F ε) y x) widths (𝓝 0) := by
    have h := (widths_rate hδ).const_mul D
    rw [mul_zero] at h
    exact squeeze_zero_norm' hw' h
  have hTc (i j) : ContinuousOn (fun x => T x i j) future := fun x hx =>
    (stress_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hx i j).continuousAt.continuousWithinAt
  let s (x : Point 2) := ∑ i, ∑ j, |strain (velocity P) x i j|
  have hsi : Integrable s := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
    have h := integrable_places (F := ℝ) (places_compact hP) hPf (strain_continuous P i j).abs
      (fun x hx => by rw [strain_places hP hx,abs_zero]) (f := fun _ => 1) continuousOn_const
    simpa only [smul_eq_mul,mul_one] using h
  have hlim : Tendsto (fun ε => ∫ x, pull P (F ε) y x) widths (𝓝 (∫ x, pull P T y x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := ((widths_rate K.rate).const_mul (B * τ⁻¹^30)).const_mul (∫ x, s x * ‖y‖)
    rw [mul_zero,mul_zero] at h
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [widths_small K.rate (mul_pos K.room hτ)] with ε hε
    have h₁ := pull_integrable hP (O := {x | τ < x 0}) (fun x hx => hC x hx)
      (fun i j => wave_continuous r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε i j) y
    rw [← integral_sub h₁ (pull_integrable hP hPf hTc y),← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hsi.mul_const _).mul_const _) (.of_forall fun x => ?_)
    rw [pull,pull,← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib,← smul_sub,← inner_sub_left,s,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    by_cases hx : x ∈ places P
    · refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      rw [mul_comm ‖y‖]
      exact mul_le_mul_of_nonneg_right (stress_error r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ
        hτ hτ₁ (hC x hx).le hε i j) (norm_nonneg _)
    · rw [strain_places hP hx,abs_zero,zero_mul,zero_mul]
  exact tendsto_nhds_unique hlim hz₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
