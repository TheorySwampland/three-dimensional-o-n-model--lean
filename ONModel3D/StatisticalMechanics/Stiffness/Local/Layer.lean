module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Region
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Move
import Mathlib.Tactic.Linarith

/-! Replacing the infinite-volume law of the signs by the law of a finite region
with positive exterior signs. For an observable of finitely many signs the
error is the sum of the truncated two-point functions from its sites to the
outer layer of the region, for arbitrary bond strengths and fields that are
nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical Topology

variable {A D Λ Ω : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ}
  {F G : (Site → Bool) → ℝ} {B C : ℝ}

/-- The sites outside a region that share a bond with it. -/
def layer (Λ : Finset Site) : Finset Site := neighborhood Λ \ Λ

theorem continuous_local (hF : DependsOn F (A : Set Site)) : Continuous F := by
  have h : F = (fun b : ↥A → Bool => F (extend b)) ∘ fun ω i => ω i.val := by
    funext ω
    exact hF fun x hx => (extend_in (fun i : ↥A => ω i.val) ⟨x, hx⟩).symm
  rw [h]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply i.val)

/-- The truncated two-point function of the signs in infinite volume. -/
def stateCovariance (J : LatticeBond → ℝ) (g : Site → ℝ) (x y : Site) : ℝ :=
  (∫ ω, sign (ω x) * sign (ω y) ∂(Frozen.state J g).toMeasure) -
    (∫ ω, sign (ω x) ∂(Frozen.state J g).toMeasure) *
      ∫ ω, sign (ω y) ∂(Frozen.state J g).toMeasure

theorem stateCovariance_law (β η : ℝ) (a : Site → ℝ) (x y : Site) :
    stateCovariance (Frozen.bond β a) (Frozen.site η a) x y = Frozen.signCovariance β η a x y := rfl

theorem tendsto_covariance (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (x y : Site) :
    Tendsto (fun Λ => Frozen.covariance Λ J g x y) atTop (𝓝 (stateCovariance J g x y)) :=
  (Frozen.tendsto_plus hJ g ((Frozen.continuous_sign x).mul (Frozen.continuous_sign y))).sub
    ((Frozen.tendsto_plus hJ g (Frozen.continuous_sign x)).mul
      (Frozen.tendsto_plus hJ g (Frozen.continuous_sign y)))

theorem covariance_eq (x y : ↥Λ) (J : LatticeBond → ℝ) (g : Site → ℝ) :
    Frozen.covariance Λ J g x.val y.val = truncated (pairs Λ J) (exterior Λ J g) x y := by
  simp only [Frozen.covariance, plus_eq_average, extend_in]
  rfl

theorem dependsOn_extend (hA : A ⊆ Λ) (hF : DependsOn F (A : Set Site)) :
    DependsOn (fun b : ↥Λ → Bool => F (extend b)) ((A.subtype (· ∈ Λ) : Finset ↥Λ) : Set ↥Λ) := by
  intro b c h
  refine hF fun x hx => ?_
  have hx' : x ∈ A := hx
  rw [show extend b x = b ⟨x, hA hx'⟩ from extend_in b ⟨x, hA hx'⟩,
    show extend c x = c ⟨x, hA hx'⟩ from extend_in c ⟨x, hA hx'⟩]
  exact h _ (by simpa using hx')

/-- The inner expectation does not see signs beyond the outer layer. -/
theorem sample_of_layer (hA : A ⊆ Λ) (hF : DependsOn F (A : Set Site)) {τ : Site → Bool}
    (hτ : ∀ z ∈ layer Λ, τ z = true) : Frozen.sample Λ J g τ F = Frozen.plus Λ J g F := by
  have hm (b : ↥Λ → Bool) {x : Site} (hx : x ∈ neighborhood Λ) :
      Frozen.merge τ b x = Frozen.merge (fun _ => true) b x := by
    by_cases h : x ∈ Λ
    · rw [Frozen.merge_in _ _ h, Frozen.merge_in _ _ h]
    · rw [Frozen.merge_out _ _ h, Frozen.merge_out _ _ h, hτ x (Finset.mem_sdiff.mpr ⟨hx, h⟩)]
  have he (b : ↥Λ → Bool) : Frozen.energy Λ J g (Frozen.merge τ b) =
      Frozen.energy Λ J g (Frozen.merge (fun _ => true) b) := by
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he => ?_)
      (Finset.sum_congr rfl fun x hx => ?_)
    · rw [hm b (endpoints_mem he).1, hm b (endpoints_mem he).2]
    · rw [hm b (subset_neighborhood _ hx)]
  have hf (b : ↥Λ → Bool) : F (Frozen.merge τ b) = F (Frozen.merge (fun _ => true) b) :=
    hF fun x hx => hm b (subset_neighborhood _ (hA hx))
  simp only [Frozen.plus, Frozen.sample_eq, Frozen.partition, he, hf]

/-- Pinning the outer layer in a larger region gives the law of the region. -/
theorem pinned_layer (hΛ : neighborhood Λ ⊆ Ω) (hA : A ⊆ Λ) (hF : DependsOn F (A : Set Site)) :
    pinned (pairs Ω J) (exterior Ω J g) ((layer Λ).subtype (· ∈ Ω)) (fun b => F (extend b)) =
      Frozen.plus Λ J g F := by
  have hΛΩ : Λ ⊆ Ω := (subset_neighborhood Λ).trans hΛ
  let P (ω : Site → Bool) : Prop := ∀ z ∈ layer Λ, ω z = true
  let H (f : (Site → Bool) → ℝ) (ω : Site → Bool) : ℝ := if P ω then f ω else 0
  have h1 (f : (Site → Bool) → ℝ) (hf : DependsOn f (A : Set Site)) :
      Frozen.plus Ω J g (H f) = Frozen.plus Λ J g f * Frozen.plus Ω J g (H fun _ => 1) := by
    rw [Frozen.plus, ← Frozen.sample_consistent hΛΩ]
    have h2 (ω : Site → Bool) : Frozen.sample Λ J g ω (H f) =
        Frozen.plus Λ J g f * H (fun _ => 1) ω := by
      have hP (b : ↥Λ → Bool) : P (Frozen.merge ω b) ↔ P ω :=
        forall₂_congr fun z hz => by rw [Frozen.merge_out _ _ (Finset.mem_sdiff.mp hz).2]
      by_cases hω : P ω
      · simp only [H, hω, ite_true, mul_one]
        rw [← sample_of_layer hA hf hω]
        simp only [Frozen.sample, hP, hω, ite_true]
      · simp only [H, hω, ite_false, mul_zero]
        simp only [Frozen.sample, Frozen.average, hP, hω, ite_false, zero_mul,
          Finset.sum_const_zero]
    simp only [h2]
    rw [Frozen.sample, Frozen.average_mul]
    rfl
  have h3 (f : (Site → Bool) → ℝ)
      (dec : ∀ b : ↥Ω → Bool, Decidable (∀ z ∈ (layer Λ).subtype (· ∈ Ω), b z = true)) :
      average (pairs Ω J) (exterior Ω J g) (fun b => @ite _ _ (dec b) (f (extend b)) 0) =
      Frozen.plus Ω J g (H f) := by
    rw [plus_eq_average]
    refine congrArg _ (funext fun b => ?_)
    have hP : (∀ z ∈ (layer Λ).subtype (· ∈ Ω), b z = true) ↔ P (extend b) := by
      constructor
      · intro h z hz
        have hzΩ : z ∈ Ω := hΛ (Finset.mem_sdiff.mp hz).1
        rw [show extend b z = b ⟨z, hzΩ⟩ from extend_in b ⟨z, hzΩ⟩]
        exact h _ (by simpa using hz)
      · intro h z hz
        rw [← extend_in b z]
        exact h _ (by simpa using hz)
    by_cases h : P (extend b)
    · rw [ite_eq_left (hP.mpr h)]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right (mt hP.mp h)]
      exact (ite_eq_right h).symm
  have hpos : 0 < Frozen.plus Ω J g (H fun _ => 1) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun b : ↥Ω → Bool =>
      H (fun _ => 1) (Frozen.merge (fun _ => true) b) * Frozen.chance Ω J g (fun _ => true) b)
      (fun b _ => mul_nonneg (by simp only [H]; split_ifs <;> simp)
        (Frozen.chance_pos _ _ _ _ _).le) (Finset.mem_univ fun _ => true))
    have hP : P (Frozen.merge (fun _ => true) fun _ : ↥Ω => true) := fun z _ => by
      by_cases hz : z ∈ Ω
      · rw [Frozen.merge_in _ _ hz]
      · rw [Frozen.merge_out _ _ hz]
    simp only [H, hP, ite_true, one_mul]
    exact Frozen.chance_pos _ _ _ _ _
  have h4 : Frozen.plus Λ J g F =
      Frozen.plus Ω J g (H F) / Frozen.plus Ω J g (H fun _ => 1) := by
    rw [h1 F hF, mul_div_cancel_right₀ _ hpos.ne']
  rw [h4, pinned_eq_div]
  refine congrArg₂ (fun a b : ℝ => a / b) ?_ ?_
  · exact (congrArg _ (funext fun b => by congr)).trans
      (h3 F fun b => Classical.propDecidable _)
  · exact (congrArg _ (funext fun b => by congr)).trans
      (h3 (fun _ => 1) fun b => Classical.propDecidable _)

/-- The cost of positive signs outside a finite region. -/
theorem abs_plus_sub_state_le (hJ : ∀ e, 0 ≤ J e) (hg : ∀ x, 0 ≤ g x) (hA : A ⊆ Λ)
    (hF : DependsOn F (A : Set Site)) (hB : ∀ ω, |F ω| ≤ B) :
    |Frozen.plus Λ J g F - ∫ ω, F ω ∂(Frozen.state J g).toMeasure| ≤
      B * ∑ x ∈ A, ∑ z ∈ layer Λ, stateCovariance J g x z := by
  have hlim : Tendsto (fun Ω => |Frozen.plus Λ J g F - Frozen.plus Ω J g F|) atTop
      (𝓝 |Frozen.plus Λ J g F - ∫ ω, F ω ∂(Frozen.state J g).toMeasure|) :=
    (tendsto_const_nhds.sub (Frozen.tendsto_plus hJ g (continuous_local hF))).abs
  have hrhs : Tendsto (fun Ω => B * ∑ x ∈ A, ∑ z ∈ layer Λ, Frozen.covariance Ω J g x z) atTop
      (𝓝 (B * ∑ x ∈ A, ∑ z ∈ layer Λ, stateCovariance J g x z)) :=
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun z _ =>
      tendsto_covariance hJ g x z).const_mul B
  refine le_of_tendsto_of_tendsto hlim hrhs ?_
  filter_upwards [eventually_ge_atTop (neighborhood Λ)] with Ω hΩ
  have hAΩ : A ⊆ Ω := (hA.trans (subset_neighborhood Λ)).trans hΩ
  have hLΩ : layer Λ ⊆ Ω := Finset.sdiff_subset.trans hΩ
  have h := abs_pinned_sub_le (pairs_nonneg (Λ := Ω) hJ) (exterior_nonneg hJ hg)
    ((layer Λ).subtype (· ∈ Ω)) (dependsOn_extend hAΩ hF) (fun b => hB (extend b))
  rw [pinned_layer hΩ hA hF, ← plus_eq_average] at h
  refine h.trans_eq (congrArg (B * ·) ?_)
  rw [← Finset.sum_subtype_of_mem (fun x => ∑ z ∈ layer Λ, Frozen.covariance Ω J g x z) hAΩ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_subtype_of_mem (fun z => Frozen.covariance Ω J g x z) hLΩ]
  exact Finset.sum_congr rfl fun z _ => (covariance_eq x z J g).symm

/-- The covariance of two local observables in infinite volume. -/
theorem abs_state_cov_le (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ)
    (hF : DependsOn F (A : Set Site)) (hB : ∀ ω, |F ω| ≤ B)
    (hG : DependsOn G (D : Set Site)) (hC : ∀ ω, |G ω| ≤ C) :
    |(∫ ω, F ω * G ω ∂(Frozen.state J g).toMeasure) -
      (∫ ω, F ω ∂(Frozen.state J g).toMeasure) * ∫ ω, G ω ∂(Frozen.state J g).toMeasure| ≤
        B * C * ∑ x ∈ A, ∑ y ∈ D, stateCovariance J g x y := by
  have cF := continuous_local hF
  have cG := continuous_local hG
  have hlim := ((Frozen.tendsto_plus hJ g (cF.mul cG)).sub ((Frozen.tendsto_plus hJ g cF).mul
    (Frozen.tendsto_plus hJ g cG))).abs
  have hrhs : Tendsto (fun Ω => B * C * ∑ x ∈ A, ∑ y ∈ D, Frozen.covariance Ω J g x y) atTop
      (𝓝 (B * C * ∑ x ∈ A, ∑ y ∈ D, stateCovariance J g x y)) :=
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      tendsto_covariance hJ g x y).const_mul _
  refine le_of_tendsto_of_tendsto hlim hrhs ?_
  filter_upwards [eventually_ge_atTop (A ∪ D)] with Ω hΩ
  have hAΩ : A ⊆ Ω := Finset.subset_union_left.trans hΩ
  have hDΩ : D ⊆ Ω := Finset.subset_union_right.trans hΩ
  have h := abs_cov_le (pairs_nonneg (Λ := Ω) hJ) (exterior Ω J g) (dependsOn_extend hAΩ hF)
    (fun b => hB (extend b)) (dependsOn_extend hDΩ hG) (fun b => hC (extend b))
  rw [plus_eq_average, plus_eq_average, plus_eq_average]
  refine h.trans_eq (congrArg (B * C * ·) ?_)
  rw [← Finset.sum_subtype_of_mem (fun x => ∑ z ∈ D, Frozen.covariance Ω J g x z) hAΩ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_subtype_of_mem (fun z => Frozen.covariance Ω J g x z) hDΩ]
  exact Finset.sum_congr rfl fun z _ => (covariance_eq x z J g).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
