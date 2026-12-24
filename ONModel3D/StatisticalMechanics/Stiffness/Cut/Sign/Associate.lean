module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Lift
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Layer
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Pair
import Mathlib.Tactic.Linarith

/-! Covariances of bounded local functions of the signs at a fixed environment.
They are bounded by the truncated two-point functions between the sites that are
read. The same bound, with the two-point functions of the infinite volume, holds
in every finite region with positive exterior signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open PhaseDiagram (LatticeBond)
open Mark (Axes)
open Color (amplitude)
open Local (extend extend_in extend_out layer pairs exterior stateCovariance pinned pairLaw
  pairCovariance single Reads Tables)
open scoped Classical Topology

variable {N : ℕ+} {A D Λ : Finset Site}

section Box

variable {J : LatticeBond → ℝ} {g : Site → ℝ} {F G : (Site → Bool) → ℝ} {B C : ℝ}

theorem dependsOn_extend (hF : DependsOn F (A : Set Site)) :
    DependsOn (fun b : ↥Λ → Bool => F (extend b)) ((A.subtype (· ∈ Λ) : Finset ↥Λ) : Set ↥Λ) := by
  intro b c h
  refine hF fun x hx => ?_
  by_cases hx' : x ∈ Λ
  · rw [show extend b x = b ⟨x, hx'⟩ from extend_in b ⟨x, hx'⟩,
      show extend c x = c ⟨x, hx'⟩ from extend_in c ⟨x, hx'⟩]
    exact h _ (by simpa using hx)
  · rw [extend_out b hx', extend_out c hx']

/-- The covariance of two local functions in a region with positive exterior signs. -/
theorem abs_box_cov_le (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (Λ : Finset Site)
    (hF : DependsOn F (A : Set Site)) (hB : ∀ ω, |F ω| ≤ B)
    (hG : DependsOn G (D : Set Site)) (hC : ∀ ω, |G ω| ≤ C) :
    |Frozen.plus Λ J g (fun ω => F ω * G ω) - Frozen.plus Λ J g F * Frozen.plus Λ J g G| ≤
      B * C * ∑ x ∈ A, ∑ y ∈ D, Frozen.covariance Λ J g x y := by
  have h := Local.abs_cov_le (Local.pairs_nonneg (Λ := Λ) hJ) (exterior Λ J g) (dependsOn_extend hF)
    (fun b => hB (extend b)) (dependsOn_extend hG) (fun b => hC (extend b))
  rw [Local.plus_eq_average, Local.plus_eq_average, Local.plus_eq_average]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    ((abs_nonneg _).trans (hB fun _ => true)) ((abs_nonneg _).trans (hC fun _ => true))))
  have hs (S : Finset Site) (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) :
      ∑ i ∈ S.subtype (· ∈ Λ), f i.val ≤ ∑ x ∈ S, f x := by
    rw [Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hf x
  have hn := Frozen.covariance_nonneg hJ Λ g
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    (hs A (fun x => ∑ y ∈ D, Frozen.covariance Λ J g x y) fun x => Finset.sum_nonneg fun y _ => hn x y)
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hs D (Frozen.covariance Λ J g x.val) (hn x.val))
  exact (Local.covariance_eq x y J g).ge

theorem stateCovariance_nonneg (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (x y : Site) :
    0 ≤ stateCovariance J g x y :=
  ge_of_tendsto' (Local.tendsto_covariance hJ g x y) fun Λ => Frozen.covariance_nonneg hJ Λ g x y

/-- Positive exterior signs decrease the truncated two-point functions. -/
theorem box_covariance_le (hJ : ∀ e, 0 ≤ J e) (hg : ∀ x, 0 ≤ g x) (Λ : Finset Site) (x y : Site) :
    Frozen.covariance Λ J g x y ≤ stateCovariance J g x y := by
  by_cases hx : x ∈ Λ ∧ y ∈ Λ
  · refine ge_of_tendsto (Local.tendsto_covariance hJ g x y) ?_
    filter_upwards [eventually_ge_atTop (neighborhood Λ)] with Ω hΩ
    have hΛ : Λ ⊆ Ω := (subset_neighborhood Λ).trans hΩ
    have hd (f : (Site → Bool) → ℝ) (hf : DependsOn f (({x, y} : Finset Site) : Set Site)) :=
      Local.pinned_layer (J := J) (g := g) hΩ (show ({x, y} : Finset Site) ⊆ Λ by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx.1
        · exact Finset.mem_singleton.mp hz ▸ hx.2) hf
    have h := Local.pinned_truncated_le (Local.pairs_nonneg (Λ := Ω) hJ)
      (Local.exterior_nonneg hJ hg) ((layer Λ).subtype (· ∈ Ω)) ⟨x, hΛ hx.1⟩ ⟨y, hΛ hx.2⟩
    rw [← Local.covariance_eq] at h
    refine Eq.trans_le ?_ h
    have h1 := hd (fun ω => sign (ω x)) fun _ _ h => congrArg sign (h x (by simp))
    have h2 := hd (fun ω => sign (ω y)) fun _ _ h => congrArg sign (h y (by simp))
    have h3 := hd (fun ω => sign (ω x) * sign (ω y)) fun _ _ h =>
      congrArg₂ (fun a b => sign a * sign b) (h x (by simp)) (h y (by simp))
    have e (b : ↥Ω → Bool) (z : Site) (hz : z ∈ Ω) : sign (extend b z) = sgn (b ⟨z, hz⟩) := by
      rw [show extend b z = b ⟨z, hz⟩ from extend_in b ⟨z, hz⟩]
      rfl
    simp only [e _ x (hΛ hx.1), e _ y (hΛ hx.2)] at h1 h2 h3
    rw [Frozen.covariance, h1, h2, h3]
  · refine le_trans (le_of_eq ?_) (stateCovariance_nonneg hJ g x y)
    have hone (z : Site) (hz : z ∉ Λ) (b : ↥Λ → Bool) : sign (Frozen.merge (fun _ => true) b z) = 1 := by
      rw [Frozen.merge_out _ _ hz]
      simp [sign]
    have hc : Frozen.average (Frozen.chance Λ J g fun _ => true) (fun _ => 1) = 1 :=
      Frozen.average_const (Frozen.sum_chance _ _ _ _) 1
    rcases not_and_or.mp hx with h | h
    · simp only [Frozen.covariance, Frozen.plus, Frozen.sample, hone x h, one_mul, hc, sub_self]
    · simp only [Frozen.covariance, Frozen.plus, Frozen.sample, hone y h, mul_one, hc, sub_self]

end Box

section Pair

variable {β s : ℝ} {E : Axes N} {η : SpinConfiguration N} {f g : Signs → ℝ} {B C : ℝ}

theorem signLaw_pairLaw (β : ℝ) (E : Axes N) (η : SpinConfiguration N) :
    signLaw β E η = pairLaw β 0 E none η := rfl

/-- One colour, in a region or in infinite volume. -/
theorem abs_single_cov_le (hβ : 0 ≤ β) (hs : 0 ≤ s) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (v : Option (Finset Site)) {F G : (Site → Bool) → ℝ}
    (hF : DependsOn F (A : Set Site)) (hB : ∀ ω, |F ω| ≤ B)
    (hG : DependsOn G (D : Set Site)) (hC : ∀ ω, |G ω| ≤ C) :
    |∫ ω, F ω * G ω ∂(single β s v a).toMeasure -
      (∫ ω, F ω ∂(single β s v a).toMeasure) * ∫ ω, G ω ∂(single β s v a).toMeasure| ≤
        B * C * ∑ x ∈ A, ∑ y ∈ D, Frozen.signCovariance β s a x y := by
  have hJ := Frozen.bond_nonneg hβ ha
  cases v with
  | none => exact Local.abs_state_cov_le hJ _ hF hB hG hC
  | some Λ =>
    have cF := Local.continuous_local hF
    have cG := Local.continuous_local hG
    rw [Local.integral_some (F := fun ω => F ω * G ω) _ _ _ _ (cF.mul cG),
      Local.integral_some _ _ _ _ cF, Local.integral_some _ _ _ _ cG]
    refine (abs_box_cov_le hJ _ Λ hF hB hG hC).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        box_covariance_le hJ (Frozen.site_nonneg hs ha) Λ x y) (mul_nonneg
          ((abs_nonneg _).trans (hB fun _ => true)) ((abs_nonneg _).trans (hC fun _ => true))))

/-- Both colours, in a region or in infinite volume. The bound is that of the
infinite volume in all cases. -/
theorem abs_pair_cov_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (v : Option (Finset Site))
    (hf : Reads A f) (hB : ∀ p, |f p| ≤ B) (hg : Reads D g) (hC : ∀ p, |g p| ≤ C) :
    |∫ p, f p * g p ∂pairLaw β s E v η -
      (∫ p, f p ∂pairLaw β s E v η) * ∫ p, g p ∂pairLaw β s E v η| ≤
        B * C * ∑ x ∈ A, ∑ y ∈ D, pairCovariance β s E η x y := by
  let P := single β s v (amplitude E.p η)
  let Q := single β s v (amplitude E.q η)
  let F (ω : Site → Bool) := ∫ ζ, f (ω, ζ) ∂Q.toMeasure
  let G (ω : Site → Bool) := ∫ ζ, g (ω, ζ) ∂Q.toMeasure
  have key (u : SpinSpace N) {F G : (Site → Bool) → ℝ} (hF : DependsOn F (A : Set Site))
      (hB : ∀ ω, |F ω| ≤ B) (hG : DependsOn G (D : Set Site)) (hC : ∀ ω, |G ω| ≤ C) :=
    abs_single_cov_le hβ hs (Local.amplitude_nonneg u η) v hF hB hG hC
  have hfg : Reads (A ∪ D) fun p => f p * g p :=
    (hf.mono Finset.subset_union_left).map₂ (hg.mono Finset.subset_union_right) (· * ·)
  rw [Local.integral_pair hfg, Local.integral_pair hf, Local.integral_pair hg]
  have h1 := key E.p (hf.left_integral Q)
    (fun ω => Local.abs_integral_le fun ζ => hB (ω, ζ)) (hg.left_integral Q)
    (fun ω => Local.abs_integral_le fun ζ => hC (ω, ζ))
  have cF : Continuous F := Local.continuous_local (hf.left_integral _)
  have cG : Continuous G := Local.continuous_local (hg.left_integral _)
  have cH : Continuous fun ω => F ω * G ω := cF.mul cG
  have cFG : Continuous fun ω => ∫ ζ, f (ω, ζ) * g (ω, ζ) ∂Q.toMeasure :=
    Local.continuous_local (hfg.left_integral Q)
  have h2 : |∫ ω, ∫ ζ, f (ω, ζ) * g (ω, ζ) ∂Q.toMeasure ∂P.toMeasure -
      ∫ ω, F ω * G ω ∂P.toMeasure| ≤
        B * C * ∑ x ∈ A, ∑ z ∈ D, Frozen.signCovariance β s (amplitude E.q η) x z := by
    rw [← integral_sub (Frozen.integral_test _ cFG) (Frozen.integral_test _ cH)]
    exact Local.abs_integral_le fun ω => key E.q (hf.right ω)
      (fun ζ => hB (ω, ζ)) (hg.right ω) fun ζ => hC (ω, ζ)
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans_eq ?_)
  simp only [pairCovariance, Finset.sum_add_distrib]
  ring

/-- The covariance of two bounded local functions of the signs at a fixed environment. -/
theorem abs_signCov_le (hβ : 0 ≤ β) (hf : ReadsSigns f A) (hB : ∀ ω, |f ω| ≤ B)
    (hg : ReadsSigns g D) (hC : ∀ ω, |g ω| ≤ C) :
    |signCov β E η f g| ≤ B * C * ∑ x ∈ A, ∑ y ∈ D, pairCovariance β 0 E η x y :=
  abs_pair_cov_le hβ le_rfl none hf hB hg hC

end Pair

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign
end
