module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! A word may start at a partly consumed table. On a word avoiding
a second deletion the absolute holding variables stay unchanged,
and the fraction of the vacuum remaining after the word increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}

omit [DecidableEq I] in
theorem vacuum_ratio (hr : 0 ≤ r) (hp : r ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    vacuum g r * vacuum g (q*p) ≤ vacuum g (q*r) * vacuum g p := by
  refine OrderedPhase.Radial.rotor_partition_lattice g.charge (g.weaken_nonneg (q*r))
    (g.weaken_mono (fun i => mul_le_of_le_one_left (hr i) (hQ i)))
    (g.weaken_mono (fun i => mul_le_mul_of_nonneg_left (hp i) (hq i))) ?_
  intro e
  let c := Real.sqrt (q (g.left e)) * Real.sqrt (q (g.right e))
  have h₁ : c ≤ 1 := (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (hQ _))).trans (Real.sqrt_le_one.mpr (hQ _))
  have hw (s : I → ℝ) : g.weaken (q*s) e = g.weaken s e * c := by
    have hq₀ (i : I) : 0 ≤ q i := hq i
    simp only [Graph.weaken,Pi.mul_apply,Real.sqrt_mul (hq₀ _)]
    unfold c
    ring
  rw [Pi.sub_apply,Pi.sub_apply,hw,hw,← mul_one_sub,← mul_one_sub]
  exact mul_le_mul_of_nonneg_right (g.weaken_mono hp e) (sub_nonneg.mpr h₁)

omit [DecidableEq I] in
theorem ratio (hr : 0 ≤ r) (hp : r ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    (Z g p)⁻¹ * Z g r ≤ (Z g (q*p))⁻¹ * Z g (q*r) := by
  have ht := (div_le_div_iff₀ (vacuum_pos g p) (vacuum_pos g (q*p))).mpr
    (vacuum_ratio g hr hp hq hQ)
  have h := ENNReal.ofReal_le_ofReal ht
  rwa [ENNReal.ofReal_div_of_pos (vacuum_pos g p),
    ENNReal.ofReal_div_of_pos (vacuum_pos g (q*p)),
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul] at h

/-- Only the letters read by a word may have lost time. -/
structure After (u : List I) (p s : I → ℝ) : Prop where
  nonneg : 0 ≤ s
  le : s ≤ p
  off : ∀ i ∉ u, s i = p i

omit [Fintype I] [DecidableEq I] in
theorem After.append (hr : After u p r) (hs : After v r s) : After (u++v) p s := by
  refine ⟨hs.nonneg,hs.le.trans hr.le,fun i hi => ?_⟩
  simp only [List.mem_append,not_or] at hi
  exact (hs.off i hi.2).trans (hr.off i hi.1)

omit [Fintype I] in
theorem integrate_on (hp : 0 ≤ p) (hu : ∀ i ∈ u, q i = 1)
    (h : ∀ s, After u p s → F s ≤ G (q*s)) :
    integrate u F p ≤ integrate u G (q*p) := by
  induction u generalizing p with
  | nil => exact h p ⟨hp,le_rfl,fun _ _ => rfl⟩
  | cons i u ih =>
    obtain ⟨hi,h₀⟩ := List.forall_mem_cons.mp hu
    rw [integrate,integrate,primitive,primitive,Pi.mul_apply,hi,one_mul]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have he : Function.update (q*p) i t = q * Function.update p i t := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      simp [hj]
    rw [he]
    refine ih (le_update_iff.mpr ⟨ht.1.le,fun j _ => hp j⟩) h₀ fun s hs => ?_
    have hr : After [i] p (Function.update p i t) :=
      ⟨le_update_iff.mpr ⟨ht.1.le,fun j _ => hp j⟩,update_le_self_iff.mpr ht.2.le,
        fun _ hj => Function.update_of_ne (by simpa using hj) _ _⟩
    exact h s (hr.append hs)

omit [Fintype I] in
private theorem integrate_factor (u : List I) (F : Reading I)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) (p : I → ℝ) :
    integrate u (fun s => a * F s) p = a * integrate u F p := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    simp only [integrate,primitive,ih]
    exact lintegral_const_mul' _ _ ha

theorem move_on (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hu : ∀ i ∈ u, q i = 1)
    (h : ∀ s, After u p s → F s ≤ G (q*s)) :
    move g u F p ≤ move g u G (q*p) := by
  rw [move,move,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,
    ← integrate_factor u _ (ENNReal.inv_ne_top.mpr (Z_pos g p).ne'),
    ← integrate_factor u _ (ENNReal.inv_ne_top.mpr (Z_pos g (q*p)).ne')]
  refine integrate_on hp hu fun s hs => ?_
  rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,← mul_assoc]
  exact mul_le_mul' (ratio g hs.nonneg hs.le hq hQ) (h s hs)

theorem move_mono (hp : 0 ≤ p) (h : ∀ s, After u p s → F s ≤ G s) :
    move g u F p ≤ move g u G p := by
  simpa only [one_mul] using move_on g (u := u) (F := F) (G := G) (q := 1)
    hp zero_le_one le_rfl (fun _ _ => rfl) (by simpa only [one_mul] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
