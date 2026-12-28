module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current

/-!
# The unit charge of a lattice limit

The flux of the current through a sphere acts on the enclosed insertions
by the infinitesimal rotation. The other insertions can be spins and
currents, and a current has no variation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian QFTInfra.Foundation QFTInfra.Theory.Symmetry MeasureTheory Filter Set
open Lattice.Bound (IsLimit)
open Stress.Geometry (radius_smul)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {a : ℕ → Spacing} {G H : Mixed} {n : ℕ} {J : Fin 3 → Point 2 → ℝ} {y : Config 2 n}
  {w : Fin n → ℝ} {c x : Point 2} {r : ℝ}

/-- The projection to the unit sphere vanishes only at the center. -/
theorem unit_cases (x : Point 2) :
    (radius x)⁻¹ • x = 0 ∨ radius ((radius x)⁻¹ • x) = 1 := by
  by_cases h : radius x = 0
  · exact .inl (by rw [h, inv_zero, zero_smul])
  · exact .inr (by rw [radius_smul (inv_nonneg.mpr (radius_nonneg x)), inv_mul_cancel₀ h])

theorem radius_projected (hr : 0 < r) (h : radius ((radius x)⁻¹ • x) = 1) :
    radius (c + r • ((radius x)⁻¹ • x) - c) = r := by
  rw [add_sub_cancel_left, radius_smul hr.le, h, mul_one]

theorem flux_of_angles (hJ : ∀ i, ContinuousOn (J i) {x | ∀ k, x ≠ y k})
    (hW : HasAngles J y w) (hr : 0 < r) (hy : ∀ k, radius (y k - c) ≠ r) :
    IntegrableOn (projected J c r) {x | radius x < r} ∧
      -(3 / r) * (∫ x in {x | radius x < r}, projected J c r x) =
        ∑ k, if radius (y k - c) < r then w k else 0 := by
  have h (k : Fin n) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < |radius (y k - c) - r| := by
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr (hy k)))] with δ hδ
    exact hδ.2
  obtain ⟨δ, h, hδ⟩ := ((eventually_all.mpr h).and (Ioo_mem_nhdsGT hr)).exists
  have hc := cut_continuous hJ hδ.1 hδ.2 h
  have he : projected (fun i x => shell r δ c x * J i x) c r = projected J c r := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases unit_cases x with h₀ | h₁
    · rw [h₀, Pi.zero_apply, zero_mul, zero_mul]
    · have hs := hδ.1
      have hd := hδ.2
      dsimp only
      rw [shell_one hδ.1 hδ.2, one_mul] <;> rw [radius_projected hr h₁]
      · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · exact pow_le_pow_left₀ hr.le (by linarith) 2
  have hi := projected_integral hc c hr
  rw [average_eq hc (half_pos hδ.1) (by linarith [hδ.1, hδ.2])
    (cut_caps hW hδ.1 hδ.2 h), neg_neg, he] at hi
  exact ⟨he ▸ projected_integrable hc c r, hi⟩

/-- The unit charge acts on all insertions of a lattice limit. -/
theorem limit_charge (hν : IsFreeBoundaryState betaChi ν) (hH : IsLimit ν z a H)
    (ha : Vanishing a) : HasInternalWardIdentity H (fun _ : Unit => vector) (fun _ => vary) := by
  intro _ n l y hy c r hr hc
  have hJ (i : Fin 3) : ContinuousOn (fun p : Point 2 => H (n + 1) (headed i l) (Fin.cons p y))
      {p | ∀ k, p ≠ y k} :=
    (hH.smooth (headed i l)).continuousOn.comp
      (continuous_pi fun k => Fin.cases continuous_id (fun j => continuous_const) k).continuousOn
      fun p hp => cons_injective hy hp
  obtain ⟨h₁, h₂⟩ := flux_of_angles (w := fun k => H n (varied l k) y) hJ
    (fun ξ hξ hs => limit_ward hν hH ha l hy hξ hs) hr hc
  refine ⟨h₁, ?_⟩
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
  exact h₂

/-- The charge depends only on the values at distinct points. -/
theorem charge_congr (h : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x →
      G n l x = H n l x)
    (hH : HasInternalWardIdentity H (fun _ : Unit => vector) (fun _ => vary)) :
    HasInternalWardIdentity G (fun _ : Unit => vector) (fun _ => vary) := by
  intro u n l y hy c r hr hc
  obtain ⟨h₁, h₂⟩ := hH u n l y hy c r hr hc
  have he : projected (fun i p => G (n + 1) (Fin.cons (vector i) l) (Fin.cons p y)) c r =
      projected (fun i p => H (n + 1) (Fin.cons (vector i) l) (Fin.cons p y)) c r := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases unit_cases x with h₀ | h₁
    · rw [h₀, Pi.zero_apply, zero_mul, zero_mul]
    · dsimp only
      rw [h _ _ _ (cons_injective hy fun k hk => hc k (by rw [← hk, radius_projected hr h₁]))]
  have h₃ : IntegrableOn (projected (fun i p => H (n + 1) (Fin.cons (vector i) l)
      (Fin.cons p y)) c r) {x : Point 2 | radius x < r} := h₁
  rw [← he] at h₃
  refine ⟨h₃, ?_⟩
  refine (congrArg (fun f => -((((2 : ℕ) : ℝ) + 1) / r) * ∫ x in {x : Point 2 | radius x < r}, f x)
    he).trans (h₂.trans (Finset.sum_congr rfl fun k _ => ?_))
  exact congrArg (fun t : ℝ => if radius (y k - c) < r then t else 0)
    (h n (varied l k) y hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
