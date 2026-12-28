module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Transfer

/-!
# The magnetic four-point reading with one remote point

A translation of the three fixed points avoids the inversion pole.
After inversion the remote point has a regular limit at zero. The
dilation and inversion weights cancel the singular fusion power.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion

open Critical Filter QFTInfra.Foundation QFTInfra.CFT Stress.Geometry Insertion.Radial
open Critical.Interaction hiding radius
open scoped Topology


namespace Infinity

variable {u v e w : Point 2} {s Δ : ℝ} {K : Kernel 2}

def quartet (u v e : Point 2) : Config 2 4 := ![0, u, v, e]

def inverted (w u v e : Point 2) (s : ℝ) : Config 2 4 :=
  ![inversion w, inversion (u + w), inversion (v + w), s • inversion (e + s • w)]

def multiplier (w u v e : Point 2) (Δ s : ℝ) :=
  radius (inversion w) ^ (2 * Δ) * radius (inversion (u + w)) ^ (2 * Δ) *
    radius (inversion (v + w)) ^ (2 * Δ) * radius (inversion (e + s • w)) ^ (2 * Δ)

theorem translation (u v : Point 2) :
    ∃ w : Point 2, w ≠ 0 ∧ u + w ≠ 0 ∧ v + w ≠ 0 := by
  let w : Point 2 := Pi.single 0 (|u 0| + |v 0| + 1)
  have he : w 0 = |u 0| + |v 0| + 1 := by simp [w]
  have hu := neg_le_abs (u 0)
  have hv := neg_le_abs (v 0)
  refine ⟨w, ?_, ?_, ?_⟩ <;> intro h <;> have h₀ := congrFun h 0 <;>
    simp only [Pi.add_apply, Pi.zero_apply, he] at h₀ <;>
    linarith only [h₀, hu, hv, abs_nonneg (u 0), abs_nonneg (v 0)]

theorem distinct (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hw : w ≠ 0) (hw₁ : u + w ≠ 0) (hw₂ : v + w ≠ 0) (e : Point 2) :
    Function.Injective (inverted w u v e 0) := by
  have hf : inverted w u v e 0 = inversion ∘ ![w, u + w, v + w, 0] := by
    funext i
    fin_cases i <;> simp [inverted, inversion]
  rw [hf]
  refine inv_injective.comp ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hu, hv, huv, huv.symm, hw, hw.symm, hw₁, hw₁.symm, hw₂, hw₂.symm]

theorem limit_inverted (w u v : Point 2) (he : e ≠ 0) :
    Tendsto (inverted w u v e) (𝓝[>] 0) (𝓝 (inverted w u v e 0)) := by
  have h := (Fold.scale_zero w).const_add e
  rw [add_zero] at h
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hid.smul ((inv_continuousAt he).tendsto.comp h)
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i <;> simp only [inverted, zero_smul]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · rw [zero_smul] at ht
    exact ht

theorem limit_multiplier (w u v : Point 2) (he : e ≠ 0) (Δ : ℝ) :
    Tendsto (multiplier w u v e Δ) (𝓝[>] 0) (𝓝 (multiplier w u v e Δ 0)) := by
  have h : Tendsto (fun s : ℝ => e + s • w) (𝓝[>] 0) (𝓝 e) := by
    simpa only [add_zero] using (Fold.scale_zero w).const_add e
  have ht := (continuous_radius.tendsto _).comp ((inv_continuousAt he).tendsto.comp h)
  have hp := ht.rpow_const (p := 2 * Δ) (Or.inl (radius_pos (inv_ne he)).ne')
  simp only [multiplier, zero_smul, add_zero]
  exact hp.const_mul _

theorem inversion_smul (hs : 0 < s) (x : Point 2) :
    inversion (s • x) = s⁻¹ • inversion x := by
  rw [inversion, inversion, radius_smul hs.le, smul_smul, smul_smul, mul_pow, mul_inv]
  congr 1
  field_simp

theorem quartet_eq (hs : 0 < s) (w u v e : Point 2) :
    (fun i => s • (1 : Tensor).mulVec (inversion (inverted w u v e s i)) + -(s • w)) =
      quartet (s • u) (s • v) e := by
  funext i
  fin_cases i <;> simp [inverted, quartet, inv_twice, inversion_smul hs, smul_add, hs.ne']

theorem weight_eq (hs : 0 < s) (w u v e : Point 2) (Δ : ℝ) :
    (∏ i, radius (inverted w u v e s i) ^ (2 * Δ)) =
      s ^ (2 * Δ) * multiplier w u v e Δ s := by
  have hp : 0 ≤ radius (inversion (e + s • w)) := Real.sqrt_nonneg _
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, inverted, Matrix.cons_val_zero,
    Matrix.cons_val_succ, radius_smul hs.le, Real.mul_rpow hs.le hp, multiplier]
  ring

theorem cancel_scale (hs : 0 < s) (Δ : ℝ) :
    s ^ (2 * Δ) * s ^ (-(4 : ℝ) * Δ) * s ^ (2 * Δ) = 1 := by
  rw [← Real.rpow_add hs, ← Real.rpow_add hs, show 2 * Δ + -4 * Δ + 2 * Δ = 0 by ring,
    Real.rpow_zero]

theorem identity (hk : Conformal K Δ) (l : Fin 4 → Fin 2)
    (hs : 0 < s) (hi : Function.Injective (inverted w u v e s))
    (hz : ∀ i, inverted w u v e s i ≠ 0) :
    s ^ (2 * Δ) * K 4 l (quartet (s • u) (s • v) e) =
      multiplier w u v e Δ s * K 4 l (inverted w u v e s) := by
  let y := inverted w u v e s
  have hinv := (hk _ l y hi).2 hz
  change K 4 l (inversion ∘ y) = (∏ j, radius (y j) ^ (2 * Δ)) * K 4 l y at hinv
  have hd := (hk _ l _ (Insertion.Radial.inv_injective.comp hi)).1 1 (-(s • w)) s (by simp) hs
  change K 4 l (fun i => s • (1 : Tensor).mulVec (inversion (inverted w u v e s i)) + -(s • w)) =
    s ^ (-((4 : ℕ) : ℝ) * Δ) * K 4 l (inversion ∘ y) at hd
  rw [quartet_eq hs, hinv] at hd
  unfold y at hd
  rw [weight_eq hs] at hd
  norm_num only [Nat.cast_ofNat] at hd
  rw [hd, ← mul_assoc, ← mul_assoc, ← mul_assoc, cancel_scale hs, one_mul]

theorem quartet_limit (hk : Conformal K Δ)
    (hK : ∀ l y, Function.Injective y → ContinuousAt (K 4 l) y)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (he : e ≠ 0) :
    ∃ C : (Fin 4 → Fin 2) → ℝ, ∀ l, Tendsto (fun s : ℝ =>
      s ^ (2 * Δ) * K 4 l (quartet (s • u) (s • v) e)) (𝓝[>] 0) (𝓝 (C l)) := by
  obtain ⟨w, hw, hw₁, hw₂⟩ := translation u v
  have hi := distinct hu hv huv hw hw₁ hw₂ e
  have ht := limit_inverted w u v he
  have hi' := ht.eventually ((Fixed.Construction.isOpen_injective_config 4).mem_nhds hi)
  have hr : Tendsto (fun s : ℝ => e + s • w) (𝓝[>] 0) (𝓝 e) := by
    simpa only [add_zero] using (Fold.scale_zero w).const_add e
  refine ⟨fun l => multiplier w u v e Δ 0 * K 4 l (inverted w u v e 0), fun l => ?_⟩
  refine ((limit_multiplier w u v he Δ).mul ((hK l _ hi).tendsto.comp ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hi', hr.eventually_ne he] with s hs hsep hne
  change 0 < s at hs
  refine (identity hk l hs hsep ?_).symm
  intro i
  fin_cases i
  · exact inv_ne hw
  · exact inv_ne hw₁
  · exact inv_ne hw₂
  · exact smul_ne_zero hs.ne' (inv_ne hne)

/-- The common coefficient in the odd comparison has a limit. -/
theorem reference_limit (hk : Conformal K Δ)
    (hK : ∀ l y, Function.Injective y → ContinuousAt (K 4 l) y)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (c : ℝ) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => s ^ (2 * Δ) *
      Fold.reference (Charge.reading K c) u v s) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨C, hC⟩ := quartet_limit hk hK hu hv huv Fold.anchor_ne
  let w (l : Fin 4 → Fin 2) := Charge.coefficient (Charge.signs 2 2) l * c ^ 4
  refine ⟨∑ l, w l * C l, (tendsto_finsetSum _ fun l _ => (hC l).const_mul (w l)).congr ?_⟩
  intro s
  have he : Fin.append [0, s • u].get [s • v, Fold.anchor].get =
      quartet (s • u) (s • v) Fold.anchor := by
    funext i
    fin_cases i <;> rfl
  rw [Fold.reference, Charge.reading, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change w l * (s ^ (2 * Δ) * K 4 l _) =
    s ^ (2 * Δ) * (Charge.coefficient (Charge.signs 2 2) l * (c ^ 4 * K 4 l _))
  unfold w
  ring

end Infinity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion
end
