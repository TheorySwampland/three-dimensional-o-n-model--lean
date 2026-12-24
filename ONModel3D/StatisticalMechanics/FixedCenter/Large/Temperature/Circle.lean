module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Gram
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
import ONModel3D.StatisticalMechanics.LeeYang.Result

/-! The two-point function in a homogeneous field on a finite quotient. It
is at least the square of the magnetization, and for two components its
values in a field and without field are entries of one Gram matrix,
xy-threshold/field.md, equations (3) and (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory LeeYang PhaseDiagram Response
open LayerBridge.Capacity (mean_const)
open scoped InnerProductSpace

section General

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T)
  (e : Fin N) (h : ℝ)

/-- The two-point function between the origin and `x` in the field `h`. -/
def two (x : T) : ℝ := mean (tilt β p e h) (fun σ => ⟪(σ 0).val, (σ x).val⟫_ℝ)

omit [AddCommGroup T] [Fintype T] in
theorem continuous_inner (x y : T) :
    Continuous fun σ : T → Spin N => ⟪(σ x).val, (σ y).val⟫_ℝ :=
  (continuous_subtypeVal.comp (continuous_apply x)).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply y))

theorem mean_inner (x y : T) :
    mean (tilt β p e h) (fun σ => ⟪(σ x).val, (σ y).val⟫_ℝ) = two β p e h (y - x) := by
  have := mean_shift β p e h (continuous_inner (0 : T) (y - x)) x
  simp only [torusShift, add_zero, add_sub_cancel] at this
  exact this

theorem two_zero : two β p e h 0 = 1 := by
  refine (congrArg (mean _) (funext fun σ => ?_)).trans (mean_const (continuous_tilt β p e h) 1)
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

variable {β e h}

theorem sq_level_le_two (hβ : 0 ≤ β) {a : Fin N} (ha : a ≠ e) (hh : 0 < h) (x : T) :
    level β p e h ^ 2 ≤ two β p e h x := by
  classical
  have hc := abs_covariance_le (I := T) (a := a) (j := e) (f := Pi.single 0 1) (g := Pi.single x 1)
    Prod.fst (target p) (J := fun _ => β) (fun _ => hβ) (fun _ k => if k = e then h else 0)
    (A := fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => rfl) ha
    (fun i => by by_cases hi : i = 0 <;> simp [hi])
    (fun i => by by_cases hi : i = x <;> simp [hi])
  dsimp only at hc
  rw [tilt_eq_potential β p h ha] at hc
  have hs (y : T) (k : Fin N) : projection (Pi.single y (1:ℝ) : T → ℝ) k =
      fun σ : T → Spin N => (σ y).val k := by
    funext σ
    simp [projection, Pi.single_apply]
  rw [hs, hs, hs, hs] at hc
  simp only [covariance, mean_transverse β p ha hh, zero_mul, sub_zero, mean_level] at hc
  have h1 := (abs_le.mp hc).1
  have h2 : two β p e h x = ∑ k, pair β p e k h x := by
    refine Eq.trans (congrArg (mean _) (funext fun σ => ?_)) (mean_finset_sum β p e h Finset.univ
      (F := fun k σ => (σ 0).val k * (σ x).val k) fun k => continuous_pair (0 : T) x k k)
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have h3 : pair β p e e h x + pair β p e a h x ≤ ∑ k, pair β p e k h x := by
    rw [← Finset.sum_pair (f := fun k => pair β p e k h x) ha.symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ hk => ?_
    exact pair_nonneg β p hβ (fun he => hk (by simp [he])) hh x
  rw [h2]
  change -pair β p e a h x ≤ pair β p e e h x - _ at h1
  nlinarith

end General

section Planar

variable {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T)
  {a e : Fin (2:ℕ+)} (h : ℝ)

theorem eq_or (ha : e ≠ a) (k : Fin (2:ℕ+)) : k = e ∨ k = a := by
  have h1 : e.val < 2 := e.isLt
  have h2 : a.val < 2 := a.isLt
  have h3 : k.val < 2 := k.isLt
  have h4 := Fin.val_ne_of_ne ha
  by_contra hk
  have h5 := Fin.val_ne_of_ne (not_or.mp hk).1
  have h6 := Fin.val_ne_of_ne (not_or.mp hk).2
  omega

theorem radius_eq_one (ha : e ≠ a) (s : Spin 2) : Plane.radius e a s = 1 := by
  have h1 := Plane.radius_sq ha s
  have h2 : s.val e ^ 2 + s.val a ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq s.val
    rw [norm_eq_of_mem_sphere, one_pow] at this
    refine Eq.trans (Fintype.sum_eq_add (f := fun k => s.val k ^ 2) e a ha fun k hk => ?_).symm this.symm
    exact absurd (eq_or ha k) (not_or.mpr hk)
  rw [h2] at h1
  exact (pow_eq_one_iff_of_nonneg (Plane.radius_nonneg s) two_ne_zero).mp h1

/-- The couplings of the circle system, equal to `β` on edges and `h` at sites. -/
def ferro (T : Type) (β h : ℝ) : (T × Fin 3) ⊕ T → ℝ := Sum.elim (fun _ => β) (fun _ => h)

theorem mean_inner_eq (ha : e ≠ a) (x y : T) :
    mean (tilt β p e h) (fun σ => ⟪(σ x).val, (σ y).val⟫_ℝ) =
      reading (Plane.charge Prod.fst (target p)) (ferro T β h)
        (XY.evaluation x / XY.evaluation y) := by
  have hm := Plane.mean_bracket (u := Prod.fst) (v := target p) (J := fun _ => β) (h := fun _ => h)
    (U := 0) ha (fun _ _ => rfl) continuous_const (continuous_inner (N := 2) x y)
  rw [← tilt_eq_energy p β e h] at hm
  rw [← hm]
  refine (congrArg (mean _) (funext fun σ => ?_)).trans (mean_const (continuous_tilt β p e h) _)
  have hc : Plane.coupling e a Prod.fst (target p) (fun _ => β) (fun _ => h) σ = ferro T β h := by
    funext k
    cases k <;> simp [Plane.coupling, ferro, radius_eq_one ha]
  rw [Plane.bracket, hc, reading]
  refine congrArg _ (funext fun θ => ?_)
  have hv (s t : Spin 2) : ⟪s.val, t.val⟫_ℝ = s.val e * t.val e + s.val a * t.val a := by
    rw [PiLp.inner_apply, Fintype.sum_eq_add e a ha fun k hk => ?_]
    · simp [mul_comm]
    exact absurd (eq_or ha k) (not_or.mpr hk)
  rw [hv, Plane.place_first, Plane.place_first, Plane.place_second, Plane.place_second,
    radius_eq_one ha, radius_eq_one ha]
  have := XY.real_div (θ x) (θ y)
  simp only [one_mul, XY.realTest, ContinuousMap.coe_mk, mul_one]
  exact this.symm

variable {β h}

theorem two_mono (hβ : 0 ≤ β) (ha : e ≠ a) (hh : 0 ≤ h) (x : T) :
    two β p e 0 x ≤ two β p e h x := by
  rw [two, two, mean_inner_eq β p 0 ha, mean_inner_eq β p h ha]
  refine reading_mono (fun k => ?_) (fun k => ?_) _ <;> cases k <;> simp [ferro, hβ, hh]

/-- The Gram inequality for a field and no field on a finite quotient. -/
theorem two_gram (hβ : 0 ≤ β) (ha : e ≠ a) (hh : 0 ≤ h) (x y : T) :
    (two β p e h y * two β p e 0 x - two β p e h x * two β p e 0 y)^2 ≤
      2 * (two β p e h (y - x) - two β p e 0 (y - x)) := by
  have hg := gram_le (q := Plane.charge Prod.fst (target p)) (A := ferro T β h) (B := ferro T β 0)
    (fun k => by cases k <;> simp [ferro, hβ]) (fun k => by cases k <;> simp [ferro, hh])
    (XY.evaluation x / XY.evaluation 0) (XY.evaluation 0 / XY.evaluation y)
  rw [div_mul_div_cancel] at hg
  simp only [← mean_inner_eq β p _ ha] at hg
  have hs (k : ℝ) (z : T) : mean (tilt β p e k) (fun σ => ⟪(σ z).val, (σ 0).val⟫_ℝ) =
      two β p e k z := congrArg (mean _) (funext fun σ => real_inner_comm _ _)
  rw [hs, hs, mean_inner, mean_inner, mean_inner, mean_inner, sub_zero] at hg
  exact hg

end Planar

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
