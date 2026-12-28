module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Report
import Mathlib.Tactic.Positivity

/-! Recover moments of the two full prefixes from local reports. At
the original point the outer degree is fixed before taking the limit.
At the shifted point the test degree is fixed independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Reports

open Filter Finset PowerSeries Real
open Meet.Sparse
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {z : ∀ s, Path (H s)} {k B : ℕ}

theorem source_prefix (h : Reports l a H z k B) (ha : Meet.PositiveScale l a) (j p : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ (H s).length,
      ∑ x ∈ (H s).law.atoms, (H s).law.q x *
        testNorm k (a s) (coeff j ((z s).first x i)) ^ p ≤ (a s)⁻¹ := by
  let d := (j+1)*p
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, h.normalized,
    step_cost ha h.length d, h.source j d] with s hs hu hn hc hr
  intro i hi
  refine (hr.prefix (H s).law.right (fun x hx => (hn x hx).1)
    ((one_le_inv₀ hs).mpr hu) hi (le_refl j)).trans ?_
  rwa [← one_div (a s), le_div_iff₀ hs]

theorem target_prefix (h : Reports l a H z k B) (ha : Meet.PositiveScale l a)
    {j : ℕ} (hj : j ≤ k) (p : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ (H s).length,
      ∑ x ∈ (H s).law.atoms, (H s).law.p x *
        realNorm (coeff j ((z s).second x i)) ^ p ≤ (a s)⁻¹ := by
  let d := (j+1)*p
  filter_upwards [ha.pos, h.normalized, step_cost ha h.length d, h.target d] with s hs hn hc hr
  intro i hi
  refine (hr.prefix (H s).law.left (fun x hx => (hn x hx).2) le_rfl hi hj).trans ?_
  rwa [← one_div (a s), le_div_iff₀ hs]

theorem second_radius {R Ω : Type*} [CommRing R] {S : Finset Ω} {w : Ω → ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) {N : RingSeminorm R} {m : ℕ} {u : ℝ}
    (hu : 0 < u) (hc : (m+1:ℝ)^3 * u ≤ 1)
    (f : Ω → PowerSeries R)
    (h : ∀ j ∈ range (m+1), ∑ x ∈ S, w x * N (coeff j (f x)) ^ 2 ≤ u⁻¹) :
    ∑ x ∈ S, w x * radius N m 1 (f x) ^ 2 ≤ (u⁻¹)^2 := by
  have hb := sum_moment hw nonempty_range_add_one
    (fun x j => N (coeff j (f x))) (fun _ _ _ _ => apply_nonneg _ _) h
  rw [card_range, Nat.cast_add, Nat.cast_one] at hb
  simp only [radius_eq, abs_one, one_pow, mul_one]
  refine hb.trans ?_
  rw [sq u⁻¹]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hu).mpr hc |>.trans_eq (one_div _))
    (inv_nonneg.mpr hu.le)

private theorem constant_cost (ha : Meet.PositiveScale l a) (m : ℕ) :
    ∀ᶠ s in l, (m+1:ℝ)^3 * a s ≤ 1 := by
  have he := ha.zero.const_mul ((m+1:ℝ)^3)
  rw [mul_zero] at he
  exact he.eventually_le_const zero_lt_one

theorem source_second (h : Reports l a H z k B) (ha : Meet.PositiveScale l a) (m : ℕ) :
    ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x *
      testNorm k (a s) (read m ((z s).first x (H s).length)) ^ 2 ≤ ((a s)⁻¹)^2 := by
  have hu := (eventually_all_finset (range (m+1))).mpr fun j _ => h.source_prefix ha j 2
  filter_upwards [hu, ha.pos, constant_cost ha m] with s hs hp hc
  refine le_trans ?_ (second_radius (N := testNorm k (a s)) (H s).law.right hp hc
    (fun x => (z s).first x (H s).length) (fun j hj => hs j hj _ le_rfl))
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg _ _) (read_le_radius _ m le_rfl _) _) ((H s).law.right x hx)

theorem target_second (h : Reports l a H z k B) (ha : Meet.PositiveScale l a) :
    ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.p x *
      testNorm k (a s) ((z s).second x (H s).length) ^ 2 ≤ ((a s)⁻¹)^2 := by
  have hu := (eventually_all_finset (range (k+1))).mpr fun _ hj =>
    h.target_prefix ha (mem_range_succ_iff.mp hj) 2
  filter_upwards [hu, ha.pos, ha.zero.eventually_le_const zero_lt_one,
    constant_cost ha k] with s hs hp hle hc
  refine le_trans ?_ (second_radius (N := realNorm) (H s).law.left hp hc
    (fun x => (z s).second x (H s).length) (fun j hj => hs j hj _ le_rfl))
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg _ _) (shrink hp.le hle _) _) ((H s).law.left x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Reports
