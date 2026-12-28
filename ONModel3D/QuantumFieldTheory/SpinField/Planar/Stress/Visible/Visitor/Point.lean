module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Ward

/-!
# The power gained by successive stress fluxes

On unit shells the separated estimate costs three powers per stress.
The volume and the differentiated conformal field supply four. The
strictly positive excess exponent forces high derivatives to vanish.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open Sphere (Reading)

variable {Δ R ρ p : ℝ} {F : Reading} {Z : Mixed} {J : Remote}
    {m k : ℕ} {y : Config 2 m}

/-- Pointwise consequence of the mixed separated estimate before
integration in the stress coordinates. -/
def PointEstimate (p : ℝ) (Z : Mixed) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (withCenter y) →
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ bs : List (Point 2), bs.length = k → ∀ u ∈ shell bs.length,
        |Z bs ρ u m l y| ≤ C * ρ ^ (-(p + 3*(k:ℝ))) * size bs

/-- Uniform over all unit shell parameters and all directions. -/
theorem scale_bound {f : Config 2 k → ℝ} {C S : ℝ} (hρ : 0 < ρ)
    (hC : 0 < C) (hS : 0 ≤ S)
    (hf : ∀ u ∈ shell k, |f u| ≤ C * ρ ^ (-(p + 3*(k:ℝ))) * S) :
    ρ ^ (4*k) * |∫ u in shell k, f u| ≤
      C * (volume.real (shell k) + 1) * ρ ^ ((k:ℝ) - p) * S := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f)
    (compact_shell k).measure_lt_top (fun u hu => by rw [Real.norm_eq_abs]; exact hf u hu)
  rw [Real.norm_eq_abs] at hb
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hρ.le (4*k))).trans ?_
  have he : ρ ^ (4*k) * ρ ^ (-(p + 3*(k:ℝ))) = ρ ^ ((k:ℝ) - p) := by
    rw [← Real.rpow_natCast ρ (4*k), ← Real.rpow_add hρ]
    congr 1
    push_cast
    ring
  rw [← he]
  have hpos : 0 ≤ C * (ρ ^ (4*k) * ρ ^ (-(p + 3*(k:ℝ)))) * S := by positivity
  linarith only [hpos]

/-- Formula (7), with a single constant for a fixed magnetic word and
a fixed derivative order. -/
theorem Ward.point_estimate (h : Ward Δ R F Z J) (hZ : PointEstimate p Z)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ bs : List (Point 2), bs.length = k →
        |actions Δ bs (F m l) y| ≤ C * ρ ^ ((k:ℝ) - p) * size bs := by
  obtain ⟨C,hC,hb⟩ := hZ l hy k
  have hm : 0 ≤ volume.real (shell k) := measureReal_nonneg
  refine ⟨C * (volume.real (shell k) + 1),by positivity,?_⟩
  filter_upwards [hb,exterior_eventually hy, self_mem_nhdsWithin,
    (eventually_lt_nhds h.positive).filter_mono nhdsWithin_le_nhds] with ρ hρ he hp hR bs hbs
  subst k
  rw [h.abs_iterate bs hp hR l he]
  exact scale_bound hp hC (size_nonneg bs) (hρ bs rfl)

theorem Ward.actions_zero (h : Ward Δ R F Z J) (hZ : PointEstimate p Z)
    (bs : List (Point 2)) (hk : p < bs.length) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) :
    actions Δ bs (F m l) y = 0 := by
  obtain ⟨C,_,hb⟩ := h.point_estimate hZ l hy bs.length
  have ht : Tendsto (fun ρ : ℝ => ρ ^ ((bs.length:ℝ)-p)) (𝓝[>] 0) (𝓝 0) := by
    have hu := (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).rpow_const (p := (bs.length:ℝ)-p)
      (Or.inr (sub_nonneg.mpr hk.le))
    rw [Real.zero_rpow (sub_pos.mpr hk).ne'] at hu
    exact hu.mono_left nhdsWithin_le_nhds
  have hl := (ht.const_mul C).mul_const (size bs)
  rw [mul_zero,zero_mul] at hl
  exact abs_nonpos_iff.mp (ge_of_tendsto hl (hb.mono fun _ hρ => hρ bs rfl))

theorem Ward.power_zero (h : Ward Δ R F Z J) (hZ : PointEstimate p Z)
    (i : Fin 3) (k : ℕ) (hk : p < k) (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) :
    power Δ i k (F m l) y = 0 := by
  rw [← actions_axis]
  exact h.actions_zero hZ _ (by simpa using hk) l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
