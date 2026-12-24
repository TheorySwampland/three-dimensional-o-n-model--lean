module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Reading
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Square integrable readings of the lengths and the dense set of polynomials,
center-kernel/projection.md, lines 150–200, applied to the lengths of
uniform-phase-diagram/arm/radial.md, lines 125–145. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {P : Type} [Fintype P] {n : ℕ} {R : ℝ}

/-- Square integrable readings of the lengths. -/
abbrev Room (P : Type) [Fintype P] (n : ℕ) (R : ℝ) := Lp ℝ 2 (boxLaw P n R)

/-- The integral over the box without the Gaussian weight. -/
def flat (n : ℕ) (R : ℝ) : C(P → ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ t, F (len t) ∂boxLaw P n R
  map_add' F G := integral_add (integrable_box (F.continuous.comp continuous_len))
    (integrable_box (G.continuous.comp continuous_len))
  map_smul' c F := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, RingHom.id_apply]

theorem flat_apply (F : C(P → ℝ, ℝ)) : flat n R F = ∫ t, F (len t) ∂boxLaw P n R := rfl

theorem flat_nonneg {F : C(P → ℝ, ℝ)}
    (h : ∀ t : P → ℝ, (∀ p, 0 ≤ t p) → (∀ p, t p ≤ R) → 0 ≤ F t) : 0 ≤ flat n R F :=
  integral_nonneg fun t => h _ (fun p => (t p).property.1) fun p => (t p).property.2

theorem flat_mono {F G : C(P → ℝ, ℝ)}
    (h : ∀ t : P → ℝ, (∀ p, 0 ≤ t p) → (∀ p, t p ≤ R) → F t ≤ G t) : flat n R F ≤ flat n R G :=
  integral_mono (integrable_box (F.continuous.comp continuous_len))
    (integrable_box (G.continuous.comp continuous_len)) fun t =>
      h _ (fun p => (t p).property.1) fun p => (t p).property.2

/-- The Gaussian weight as a continuous function. -/
def densityC : C(P → ℝ, ℝ) := ⟨density, continuous_density⟩

theorem gauss_eq_flat (F : C(P → ℝ, ℝ)) : gauss n R F = flat n R (F * densityC) := rfl

/-- Restriction to the box. -/
def onBox (R : ℝ) (F : C(P → ℝ, ℝ)) : C(P → Set.Icc (0 : ℝ) R, ℝ) := F.comp ⟨len, continuous_len⟩

/-- A continuous reading as a square integrable one. -/
def place (n : ℕ) (R : ℝ) : C(P → ℝ, ℝ) →ₗ[ℝ] Room P n R where
  toFun F := ContinuousMap.toLp 2 (boxLaw P n R) ℝ (onBox R F)
  map_add' F G := map_add (ContinuousMap.toLp 2 (boxLaw P n R) ℝ) (onBox R F) (onBox R G)
  map_smul' c F := map_smul (ContinuousMap.toLp 2 (boxLaw P n R) ℝ) c (onBox R F)

theorem inner_place (F G : C(P → ℝ, ℝ)) : ⟪place n R F, place n R G⟫_ℝ = flat n R (F * G) := by
  change ⟪ContinuousMap.toLp 2 (boxLaw P n R) ℝ (onBox R F),
    ContinuousMap.toLp 2 (boxLaw P n R) ℝ (onBox R G)⟫_ℝ = _
  rw [ContinuousMap.inner_toLp]
  exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

theorem norm_place_sq (F : C(P → ℝ, ℝ)) : ‖place n R F‖ ^ 2 = flat n R (F * F) := by
  rw [← real_inner_self_eq_norm_sq, inner_place]

/-- Polynomials of the lengths are dense. -/
theorem eq_zero_of_inner_val {y : Room P n R} (h : ∀ φ, ⟪y, place n R (val φ)⟫_ℝ = 0) : y = 0 := by
  let A : MvPolynomial P ℝ →ₐ[ℝ] C(P → Set.Icc (0 : ℝ) R, ℝ) :=
    { toFun := fun φ => onBox R (val φ)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun p q => by rw [map_mul]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun p q => by rw [map_add]; rfl
      commutes' := fun c => by rw [AlgHom.commutes]; rfl }
  have hs : A.range.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro s t hn
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hn
    refine ⟨_, ⟨A (X p), ⟨X p, rfl⟩, rfl⟩, ?_⟩
    change val (X p) (len s) ≠ val (X p) (len t)
    simp only [val_apply, eval_X]
    intro he
    refine hp (Subtype.ext ?_)
    have h2 : (s p : ℝ) ^ 2 = (t p : ℝ) ^ 2 := by
      change (s p : ℝ) ^ 2 / 2 = (t p : ℝ) ^ 2 / 2 at he
      linarith only [he]
    exact (pow_left_inj₀ (s p).property.1 (t p).property.1 two_ne_zero).mp h2
  have hd : Dense (Set.range A) := by
    intro F
    have hF : F ∈ A.range.topologicalClosure := hs ▸ Algebra.mem_top
    exact hF
  have hl : DenseRange (ContinuousMap.toLp (E := ℝ) 2 (boxLaw P n R) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (boxLaw P n R) ℝ (by norm_num)
  have hc : DenseRange fun φ : MvPolynomial P ℝ => place n R (val φ) :=
    hl.comp (f := A) hd (ContinuousMap.toLp 2 (boxLaw P n R) ℝ).continuous
  exact hc.eq_zero_of_inner_left ℝ h

/-- A continuous factor can be moved to the other side. -/
theorem exists_factor (y : Room P n R) (c : C(P → ℝ, ℝ)) :
    ∃ z : Room P n R, ∀ F, ⟪z, place n R F⟫_ℝ = ⟪y, place n R (c * F)⟫_ℝ := by
  let c' := onBox R c
  have hm : MemLp (fun t => c' t * y t) 2 (boxLaw P n R) :=
    MemLp.of_le_mul (c := ‖c'‖) (Lp.memLp y)
      (c'.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y))
      (ae_of_all _ fun t => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (c'.norm_coe_le_norm t) (norm_nonneg _)))
  refine ⟨MemLp.toLp _ hm, fun F => ?_⟩
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hm, (onBox R F).coeFn_toLp (p := 2) (𝕜 := ℝ) (boxLaw P n R),
    (onBox R (c * F)).coeFn_toLp (p := 2) (𝕜 := ℝ) (boxLaw P n R)] with t h1 h2 h3
  change ⟪_, ContinuousMap.toLp 2 (boxLaw P n R) ℝ (onBox R F) t⟫_ℝ =
    ⟪y t, ContinuousMap.toLp 2 (boxLaw P n R) ℝ (onBox R (c * F)) t⟫_ℝ
  rw [h1, h2, h3]
  simp only [RCLike.inner_apply, conj_trivial]
  change F (len t) * (c (len t) * y t) = c (len t) * F (len t) * y t
  ring

/-- A bound of the integrand bounds the mean square. -/
theorem norm_place_le {F : C(P → ℝ, ℝ)} {B : ℝ}
    (h : ∀ t : P → ℝ, (∀ p, 0 ≤ t p) → (∀ p, t p ≤ R) → |F t| ≤ B) :
    ‖place n R F‖ ^ 2 ≤ B ^ 2 * (boxLaw P n R).real Set.univ := by
  rw [norm_place_sq, flat_apply]
  refine (integral_mono (integrable_box ((F * F).continuous.comp continuous_len))
    (integrable_const (B ^ 2)) fun t => ?_).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
  have := h (len t) (fun p => (t p).property.1) fun p => (t p).property.2
  change F (len t) * F (len t) ≤ B ^ 2
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
