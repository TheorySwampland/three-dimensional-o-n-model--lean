module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Face
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Result

/-! Products of two orthogonal components near one site, one of them with the
lattice Laplacian, as a family for the distant prediction, summable/double.md
section 两个小对 and continuity/prediction.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory ProbabilityTheory
open Infrared (step scalarLaplace)
open Radial (rad)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2 shift translate)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Family Direction)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The parameters of a class of twins: amplitude of the Laplacian, the heights
of the potential, of the starred window and of the ordinary window, the radius
of the supports and the normalization. -/
structure Shape where
  amplitude : ℝ
  potential : ℝ
  star : ℝ
  plain : ℝ
  radius : ℕ
  factor : ℝ

/-- A starred window and an ordinary window near a site. -/
structure Shape.Fits (s : Shape) (x : Site) (P w : Site →₀ ℝ) : Prop where
  near : ∀ y ∈ P.support, dist y x ≤ s.radius
  near' : ∀ y ∈ w.support, dist y x ≤ s.radius
  low : ∀ y, |P y| ≤ s.potential
  mid : ∀ y, |(s.amplitude • scalarLaplace P) y| ≤ s.star
  high : ∀ y, |w y| ≤ s.plain

/-- The twins of a shape in both orders of the components. -/
def Twin (i j : Fin N) (s : Shape) (x : Site) (F : SpinConfiguration N → ℝ) : Prop :=
  ∃ P w : Site →₀ ℝ, s.Fits x P w ∧
    ((F = fun σ => s.factor * (field i (s.amplitude • scalarLaplace P) σ * field j w σ)) ∨
      F = fun σ => s.factor * (field i w σ * field j (s.amplitude • scalarLaplace P) σ))

/-- Lattice motions commuting with the Laplacian. -/
structure IsMotion (θ : Site → Site) : Prop where
  injective : Function.Injective θ
  isometry : Isometry θ
  laplace : ∀ f : Site →₀ ℝ, (scalarLaplace f).mapDomain θ = scalarLaplace (f.mapDomain θ)

theorem IsFace.motion {n : Normal} (hn : IsFace n) (m : ℤ) : IsMotion (n.mirror m) :=
  ⟨(n.mirror_involutive m).injective,n.mirror_isometry m,laplace_reflect hn m⟩

theorem motion_add (a : Site) : IsMotion (a + ·) where
  injective := add_right_injective a
  isometry := isometry_add_left a
  laplace f := by
    have hi : Function.Injective (a + ·) := add_right_injective a
    ext x
    have hx : x = a + (-a + x) := by abel
    have e (y : Site) : f.mapDomain (a + ·) (a + y) = f y :=
      Finsupp.mapDomain_apply_of_injective hi _ _
    rw [sum_neighbour,hx,Finsupp.mapDomain_apply_of_injective hi,sum_neighbour]
    simp only [e,add_assoc a]

theorem map_bound {θ : Site → Site} (hθ : Function.Injective θ) {f : Site →₀ ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) (y : Site) : |f.mapDomain θ y| ≤ C := by
  by_cases h : y ∈ Set.range θ
  · obtain ⟨x,rfl⟩ := h
    rw [Finsupp.mapDomain_apply_of_injective hθ]
    exact hf x
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h,abs_zero]
    exact hC

theorem Shape.Fits.move {s : Shape} {x : Site} {P w : Site →₀ ℝ} (h : s.Fits x P w)
    {θ : Site → Site} (hθ : IsMotion θ) : s.Fits (θ x) (P.mapDomain θ) (w.mapDomain θ) := by
  classical
  have hs (u : Site →₀ ℝ) (hu : ∀ y ∈ u.support, dist y x ≤ s.radius) :
      ∀ y ∈ (u.mapDomain θ).support, dist y (θ x) ≤ s.radius := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    rw [hθ.isometry.dist_eq]
    exact hu z hz
  refine ⟨hs P h.near,hs w h.near',map_bound hθ.injective ((abs_nonneg _).trans (h.low 0)) h.low,
    fun y => ?_,map_bound hθ.injective ((abs_nonneg _).trans (h.high 0)) h.high⟩
  rw [← hθ.laplace,← Finsupp.mapDomain_smul]
  exact map_bound hθ.injective ((abs_nonneg _).trans (h.mid 0)) h.mid y

theorem Twin.move {s : Shape} {x : Site} {F : SpinConfiguration N → ℝ} (h : Twin i j s x F)
    {θ : Site → Site} (hθ : IsMotion θ) : Twin i j s (θ x) fun σ => F (σ ∘ θ) := by
  obtain ⟨P,w,hf,h⟩ := h
  refine ⟨_,_,hf.move hθ,h.imp (fun e => ?_) fun e => ?_⟩ <;>
    · rw [e]
      funext σ
      dsimp only
      rw [field_map,field_map,Finsupp.mapDomain_smul,hθ.laplace]

/-- The supports of the starred window. -/
theorem Shape.Fits.starred {s : Shape} {x : Site} {P w : Site →₀ ℝ} (h : s.Fits x P w) :
    ∀ y ∈ (s.amplitude • scalarLaplace P).support, dist y x ≤ (s.radius + 1 : ℕ) := by
  intro y hy
  refine laplace_support (A := fun y => dist y x ≤ (s.radius + 1 : ℕ)) (fun z hz k => ?_) y
    (Finsupp.support_smul hy)
  have h1 := h.near z hz
  have h2 : dist (step k) 0 ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).mpr fun l => ?_
    rw [Radial.step_apply,Int.dist_eq]
    split_ifs <;> simp
  have h3 : dist (-step k) 0 ≤ 1 := by rwa [← neg_zero,dist_neg_neg]
  have h4 (u : Site) (hu : dist u 0 ≤ 1) : dist (z + u) x ≤ (s.radius + 1 : ℕ) := by
    have := dist_triangle (z+u) z x
    rw [show dist (z+u) z = dist u 0 by simp [dist_eq_norm]] at this
    push_cast
    linarith
  exact ⟨by push_cast; linarith,h4 _ h3,h4 _ h2⟩

theorem field_abs_le (i : Fin N) {u : Site →₀ ℝ} {x : Site} {r : ℕ} {C : ℝ}
    (hs : ∀ y ∈ u.support, dist y x ≤ r) (hu : ∀ y, |u y| ≤ C) (σ : SpinConfiguration N) :
    |field i u σ| ≤ C * (2*r+1)^3 := by
  classical
  have h1 (y : Site) : |(σ y).val i| ≤ 1 := by
    have h := PiLp.norm_apply_le (σ y).val i
    rwa [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp (σ y).property] at h
  have hc : u.support ⊆ (box r).image (x + ·) := by
    intro y hy
    refine Finset.mem_image.mpr ⟨y-x,mem_box.mpr fun l => ?_,by simp⟩
    have := (dist_le_pi_dist y x l).trans (hs y hy)
    rw [Int.dist_eq] at this
    exact_mod_cast this
  have h2 : (u.support.card : ℝ) ≤ (2*r+1)^3 := by
    refine (Nat.cast_le.mpr ((Finset.card_le_card hc).trans Finset.card_image_le)).trans_eq ?_
    rw [Pressure.box_card]
    push_cast
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun y _ => ?_).trans
    ?_)
  · rw [abs_mul]
    exact (mul_le_mul (hu y) (h1 y) (abs_nonneg _) ((abs_nonneg _).trans (hu y))).trans_eq
      (mul_one C)
  · rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans (hu x))

/-- The normalizing factor makes every twin of variance at most one. -/
def Shape.Normal (s : Shape) : Prop :=
  0 < s.factor ∧ s.factor * (s.star * s.plain * (2*(s.radius+1)+1)^6) ≤ 1

theorem twin_family (I : Input β i j ν) {s : Shape} (hs : s.Normal) :
    Family ν.toMeasure (s.radius+1) (Twin i j s) where
  reflection := I.reflection
  localize := by
    rintro x F ⟨P,w,hf,h⟩
    have h1 : ∀ y ∈ (s.amplitude • scalarLaplace P).support,
        y ∈ Metric.closedBall x (s.radius+1 : ℕ) := hf.starred
    have h2 : ∀ y ∈ w.support, y ∈ Metric.closedBall x (s.radius+1 : ℕ) := fun y hy =>
      (hf.near' y hy).trans (by push_cast; linarith)
    have hc (a b : Fin N) (u v : Site →₀ ℝ) :
        Continuous fun σ => s.factor * (field a u σ * field b v σ) :=
      continuous_const.mul ((continuous_field a u).mul (continuous_field b v))
    rcases h with rfl | rfl
    · refine ⟨(hc _ _ _ _).measurable,(hc _ _ _ _).memLp_of_hasCompactSupport (.of_compactSpace _),
        fun σ τ e => ?_⟩
      simp only [field_congr h1 e,field_congr h2 e]
    · refine ⟨(hc _ _ _ _).measurable,(hc _ _ _ _).memLp_of_hasCompactSupport (.of_compactSpace _),
        fun σ τ e => ?_⟩
      simp only [field_congr h1 e,field_congr h2 e]
  bound := by
    rintro x F ⟨P,w,hf,h⟩
    have n1 : 0 ≤ s.star := (abs_nonneg _).trans (hf.mid 0)
    have n2 : 0 ≤ s.plain := (abs_nonneg _).trans (hf.high 0)
    have b1 (a : Fin N) (σ : SpinConfiguration N) := field_abs_le a hf.starred hf.mid σ
    have b2 (a : Fin N) (σ : SpinConfiguration N) := field_abs_le (r := s.radius+1) a
      (fun y hy => (hf.near' y hy).trans (by push_cast; linarith)) hf.high σ
    have b3 (a b : Fin N) (σ : SpinConfiguration N) :
        |s.factor * (field a (s.amplitude • scalarLaplace P) σ * field b w σ)| ≤ 1 := by
      rw [abs_mul,abs_of_pos hs.1,abs_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (b1 a σ) (b2 b σ) (abs_nonneg _)
        (by positivity)) hs.1.le).trans (le_trans (le_of_eq ?_) hs.2)
      push_cast
      ring
    have hF : ∀ σ, |F σ| ≤ 1 := by
      intro σ
      rcases h with rfl | rfl
      · exact b3 i j σ
      · have := b3 j i σ
        rwa [mul_comm (field j _ σ)] at this
    have hc : Continuous F := by
      rcases h with rfl | rfl <;>
        exact continuous_const.mul ((continuous_field _ _).mul (continuous_field _ _))
    refine (variance_le_expectation_sq hc.aestronglyMeasurable).trans ?_
    have h1 : (∫ _ : SpinConfiguration N, (1:ℝ) ∂ν.toMeasure) = 1 := by simp
    refine le_trans ?_ h1.le
    exact integral_mono (integrable (hc.pow 2)) (integrable continuous_const) fun σ =>
      (sq_le_one_iff_abs_le_one _).mpr (hF σ)
  move h a := h.move (motion_add a)
  mirror h n hn d := h.move (IsFace.motion (by
    cases hn with
    | coordinate i => exact .axis i
    | diagonal i j h => exact .diag i j h 1 (.inl rfl)) d)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
