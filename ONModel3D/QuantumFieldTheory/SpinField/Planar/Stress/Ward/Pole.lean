module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Dilation

/-! One magnetic pole at the center and one unit-distance spectator.
The same family of dilation cutoffs measures a single charge at small radii
and the sum of both charges at large radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux.Pole

open QFTInfra.CFT
open StressTensor.Charge (Window shell e e_ne uniform_gap)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {χ : ℝ → ℝ} {f F : Point 2 → ℝ} {j : ℕ}

def centers : Config 2 2 := ![0, e]
def colors (p q : Fin 2) : Fin 2 → Fin 2 := ![p, q]

def coefficient (Δ : ℝ) (p q : Fin 2) : ℝ :=
  if p = q then -(3 * Δ) / (8 * Real.pi) else 0

theorem unit_radius : radius e = 1 := by
  norm_num [radius, e, Fin.sum_univ_succ]

theorem injective : Function.Injective centers := Matrix.injective_pair_iff_ne.mpr e_ne.symm

theorem distinct {x : Point 2} (hx : x ≠ 0) (he : x ≠ e) :
    Function.Injective (Fin.cons x centers) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, injective⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hx hi.symm
  exact he hi.symm

theorem inner_separated (w : Window Δ χ f F) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ tsupport (shell χ), Function.Injective
      (Fin.cons (t • u) centers) := by
  have hf := uniform_gap w.shell_compact.isCompact (isCompact_singleton (x := e))
    (fun t u => t • u) (fun _ y => y) (by fun_prop) (by fun_prop)
    (by rintro u _ _ rfl; simpa using e_ne.symm)
  filter_upwards [self_mem_nhdsWithin, hf] with t ht h u hu
  exact distinct (smul_ne_zero (ne_of_gt ht) (w.shell_ne hu)) (h u hu e rfl)

theorem outer_separated (w : Window Δ χ f F) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ tsupport (shell χ), Function.Injective
      (Fin.cons (t⁻¹ • u) centers) := by
  have hf := uniform_gap w.shell_compact.isCompact (isCompact_singleton (x := e))
    (fun _ u => u) (fun t y => t • y) (by fun_prop) (by fun_prop)
    (fun u hu _ _ => by simpa using w.shell_ne hu)
  filter_upwards [self_mem_nhdsWithin, hf] with t ht h u hu
  refine distinct (smul_ne_zero (inv_ne_zero (ne_of_gt ht)) (w.shell_ne hu)) ?_
  intro he
  apply h u hu e rfl
  rw [← he, smul_inv_smul₀ (ne_of_gt ht)]

theorem inner_reading (hg : G.IsConformal (fun _ => Δ)) (h : Apart j centers)
    (w : Window Δ χ f F) (p q : Fin 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), reading G (colors p q) centers χ t = dilation G (colors p q) 0 j centers := by
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/4 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs, inner_separated w] with t ht ht' hd
  change 0 < t at ht
  have hc (i : Fin 2) : Window.cutoff χ t =ᶠ[𝓝 (centers i)] fun _ => ![(1:ℝ), 0] i := by
    fin_cases i
    · simpa [centers] using Window.near_cutoff w.inner ht ht' 0 (by simp)
    simpa [centers] using Window.far_cutoff w.outer ht ht' 0 (by simp)
  rw [reading_eq hg (colors p q) h w ht ![1, 0] hc hd]
  simp [Fin.sum_univ_two, originCharge, centers]

theorem outer_reading (hg : G.IsConformal (fun _ => Δ)) (h : Apart j centers)
    (w : Window Δ χ f F) (p q : Fin 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), reading G (colors p q) centers χ t⁻¹ =
      dilation G (colors p q) 0 j centers + dilation G (colors p q) 1 j centers +
        translation G (colors p q) 1 0 j centers := by
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs, outer_separated w] with t ht ht' hd
  change 0 < t at ht
  have hc (i : Fin 2) : Window.cutoff χ t⁻¹ =ᶠ[𝓝 (centers i)] fun _ => 1 := by
    have hr : Continuous (fun z : Point 2 => radius (t • z) ^ 2) :=
      Window.radius_square_smooth.continuous.comp (by fun_prop)
    have he : radius (t • centers i) ^ 2 < 1 := by
      fin_cases i
      · simp [centers, radius]
      · change radius (t • e) ^ 2 < 1
        rw [Geometry.radius_smul ht.le, unit_radius, mul_one]
        nlinarith
    filter_upwards [hr.continuousAt.eventually_lt_const he] with z hz
    rw [Window.cutoff, inv_inv]
    exact w.inner _ (by rw [abs_of_nonneg (sq_nonneg _)]; exact hz.le)
  rw [reading_eq hg (colors p q) h w (inv_pos.mpr ht) (fun _ => 1) hc hd]
  simp [Fin.sum_univ_two, originCharge, centers, e, Fin.sum_univ_three, add_assoc]

/-- Three-point form on the reference configuration. -/
theorem shell_pair (hg : G.IsConservedTraceless) (ht : HasStressThreePoint G Δ)
    (p q : Fin 2) {x : Point 2} (hx : Function.Injective (Fin.cons x centers)) (A : Tensor) :
    (∑ a, ∑ b, A a b * entry G (colors p q) centers a b x) =
      coefficient Δ p q * (1 / (radius x ^ 3 * radius (x-e) ^ 3)) *
        (∑ a, ∑ b, A a b * threePointPolarization x 0 e a b) := by
  have he := (Fin.cons_injective_iff.mp hx).1
  have hx₀ : x ≠ 0 := fun h => he ⟨0, h.symm⟩
  have hx₁ : x ≠ e := fun h => he ⟨1, h.symm⟩
  rw [← entry_expansion hg (colors p q) hx A]
  have hl : (Fin.cons (.inr A) (.inl ∘ (colors p q)) : Fin 3 → Fin 2 ⊕ Tensor) =
      ![.inr A, .inl p, .inl q] := by funext i; fin_cases i <;> rfl
  have hy : (Fin.cons x centers : Config 2 3) = ![x, 0, e] := by funext i; fin_cases i <;> rfl
  rw [hl, hy]
  rw [ht p q x 0 e hx₀ hx₁ e_ne.symm A, zero_sub, Geometry.radius_neg,
    unit_radius, Real.one_rpow, sub_zero, coefficient]
  split <;> simp

end WardFlux.Pole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
