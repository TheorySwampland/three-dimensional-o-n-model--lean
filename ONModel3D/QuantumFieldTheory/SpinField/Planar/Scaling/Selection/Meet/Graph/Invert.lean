module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Template
import Mathlib.Tactic.Positivity

/-! Lift the componentwise template estimates to matrix inverse entries,
at every fixed degree separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Asymptotics Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → Slot} {K : ℝ}

theorem Growth.centered (h : Growth l a F) (hk : 0 < K) (hcost : ∀ s, (F s).cost = K)
    (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in l, radius realNorm m (√(a s))⁻¹
      (PowerSeries.C (coeff 0 (F s).series) - (F s).series) ≤ δ := by
  have hs := IsLittleO.fun_sum (s := range m)
    (A := fun j s => |coeff (j+1) (F s).series| * |(√(a s))⁻¹| ^ (j+1))
    (fun j _ => h.positive j)
  simp only [hcost] at hs
  filter_upwards [((isLittleO_const_iff hk.ne').mp hs).eventually_le_const hd] with s he
  simpa only [radius_eq, sum_range_succ', map_sub, coeff_C, Nat.succ_ne_zero,
    ↓reduceIte, zero_sub, sub_self, realNorm_eq, abs_zero, zero_mul,
    abs_neg, add_zero] using he

namespace Template

variable {I : Type} [Fintype I] [DecidableEq I] {T : ι → Template I}

/-- A common bound for all entries of the finite formal inverse at the
dilated radius. The order is fixed before using the small displacement. -/
theorem bounded (hk : 0 < K) (hr : ∀ᶠ s in l, (T s).Regular K)
    (hg : ∀ i j, Growth l a (fun s => (T s).entry K i j)) (m : ℕ) :
    ∀ᶠ s in l, Entries (radius realNorm m (√(a s))⁻¹) (T s).inverse (2*K) := by
  let d := (Fintype.card I : ℝ)^2 * K
  have hd : 0 ≤ d := by unfold d; positivity
  let δ := (1/2) / (1+d)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : d * δ ≤ 1/2 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hall := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (hg i j).centered hk (fun _ => rfl) m hδ
  filter_upwards [hr, hall] with s hs he
  exact hs.radius_bound he hu

/-- Evaluating inverse entries loses only a fixed scalar, paid with
one more input power. The indices may vary with the visit. -/
theorem control (ha : PositiveScale l a) (hk : 0 < K)
    (hr : ∀ᶠ s in l, (T s).Regular K)
    (hg : ∀ i j, Growth l a (fun s => (T s).entry K i j))
    (he : ∀ i j, Control l a (fun s => (T s).entry K i j))
    (i j : ι → I) : Control l a (fun s => (T s).slot K (i s) (j s)) := by
  refine ⟨fun m => (bounded hk hr hg m).mono fun s hs => hs (i s) (j s), ?_⟩
  intro R
  have hall := eventually_all.mpr fun p => eventually_all.mpr fun q => (he p q).accuracy (R+1)
  filter_upwards [hall, eventually_ge_atTop (2*(R+1))] with m hm hlarge
  have hm' := eventually_all.mpr fun p => eventually_all.mpr fun q => hm p q
  have hbound := eventually_all.mpr fun p => eventually_all.mpr fun q => (he p q).bounded m
  let C := (Fintype.card I : ℝ)^2 * (2*K)^2 * (1+K)
  have ht := ha.zero.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hr, hm', hbound, bounded hk hr hg m, ha.pos,
      ha.zero.eventually_le_const zero_lt_one, ht.eventually_le_const zero_lt_one]
    with s hreg hclose hb hi hp hu hC
  have hroot := Real.sqrt_pos.mpr hp
  have hs : √(a s) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have hd : (((√(a s))⁻¹)⁻¹) ^ (m+1) ≤ a s ^ (R+1) := by
    rw [inv_inv]
    refine (pow_le_pow_of_le_one hroot.le hs (hlarge.trans (Nat.le_succ _))).trans_eq ?_
    rw [pow_mul, Real.sq_sqrt hp.le]
  have hmt : Entries realNorm (evaluate m (T s).matrix - (T s).prediction) (a s ^ (R+1)) := by
    intro p q
    rw [realNorm_eq, Matrix.sub_apply, abs_sub_comm]
    exact hclose p q
  apply (hreg.accuracy ((one_le_inv₀ hroot).mpr hs) hd hb hi hmt (i s) (j s)).trans
  rw [pow_succ (a s) R, mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hp.le _) hC

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
