module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Chain

/-! Two double labels, each with an auxiliary label at its own distance,
large-charge/tensorhardy.md, (9). Two parallel planes separate the centers and
each half is compared with its own mirror image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open Threshold (BoundaryState)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem mirror_same (k : Fin 3) (K : ℤ) (x : Site) :
    (Normal.axis k).mirror K x k = K - x k := by
  simp [Normal.mirror]
  ring

theorem mirror_other {k l : Fin 3} (hkl : l ≠ k) (K : ℤ) (x : Site) :
    (Normal.axis k).mirror K x l = x l := by
  simp [Normal.mirror, Pi.single_eq_of_ne hkl]

section
variable (hij : i ≠ j) (h : BoundaryState β ν) {r : ℕ} {c : ℝ}
include hij h

/-- A bounded inner doubling ratio persists up to four times the radius. -/
theorem axial_four (hr : 16 ≤ r) (hc : 1 ≤ c) (hg : axial i j ν (r / 16) ≤ c * axial i j ν r) :
    axial i j ν r ≤ c ^ 4 * axial i j ν (4 * r) := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have key (n : ℕ) : axial i j ν (r / 16 + n * (r - r / 16)) ≤
      c * axial i j ν (r / 16 + (n + 1) * (r - r / 16)) := by
    induction n with
    | zero =>
      rw [zero_mul, add_zero, zero_add, one_mul, show r / 16 + (r - r / 16) = r by omega]
      exact hg
    | succ n ih =>
      have hs := (Axis.reading_one h i j).logConvex (a := r / 16 + n * (r - r / 16))
        (b := r / 16 + (n + 1 + 1) * (r - r / 16)) (s := r / 16 + (n + 1) * (r - r / 16)) (by ring)
      have hp : 0 < axial i j ν (r / 16 + (n + 1) * (r - r / 16)) :=
        axial_pos hij h (by omega)
      have hq := axial_nonneg (i := i) (j := j) h (r / 16 + (n + 1 + 1) * (r - r / 16))
      change axial i j ν _ ^ 2 ≤ axial i j ν _ * axial i j ν _ at hs
      refine le_of_mul_le_mul_left ?_ hp
      have := mul_le_mul_of_nonneg_right ih hq
      linarith only [hs, this]
  have h1 := key 1
  have h2 := key 2
  have h3 := key 3
  have h4 := key 4
  have he : axial i j ν (r / 16 + (4 + 1) * (r - r / 16)) ≤ axial i j ν (4 * r) :=
    axial_anti h (by omega)
  rw [one_mul, show r / 16 + (r - r / 16) = r by omega] at h1
  calc axial i j ν r ≤ _ := h1
    _ ≤ c * (c * (c * (c * axial i j ν (r / 16 + (4 + 1) * (r - r / 16))))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hc0.le
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hc0.le
        exact mul_le_mul_of_nonneg_left h4 hc0.le
    _ ≤ c * (c * (c * (c * axial i j ν (4 * r)))) := by gcongr
    _ = _ := by ring

/-- One double label with its auxiliary label against the mirror image at
distance `2 * r` along the axis `k`. -/
theorem half_norm (hr : 64 ≤ r) (hc : 1 ≤ c) (hg : axial i j ν (r / 16) ≤ c * axial i j ν r)
    (x : Site) (k : Fin 3) {e : ℤ} (he : e = 1 ∨ e = -1) :
    let θ := (Normal.axis k).mirror (2 * x k + 4 * e * r)
    Growth.table i j ν ({x + axis r} + {θ x, θ x}) ({x, x} + {θ (x + axis r)}) ≤
      3880 * c ^ 6 * (double i j ν (r / 64) ^ 2 * axial i j ν r) := by
  intro θ
  have hn := nonneg hij h
  have ha := axial_anti (i := i) (j := j) h
  have hco (z : Site) (l : Fin 3) (hz : r ≤ (z l).natAbs) : charge i j 1 ν z ≤ axial i j ν r :=
    (charge_le_coord h z l).trans (ha hz)
  have hra (z : Site) (l : Fin 3) (hz : r ≤ (z l).natAbs) : r ≤ radius z :=
    hz.trans (Growth.coord_le z l)
  have hv0 : (x + axis r) 0 = x 0 + r := by simp [axis]
  have hvk (hk : k ≠ 0) : (x + axis r) k = x k := by simp [axis, Pi.single_eq_of_ne hk]
  have t1 (z : Site) : θ z k = 2 * x k + 4 * e * r - z k := mirror_same k _ z
  have t2 (hk : k ≠ 0) (z : Site) : θ z 0 = z 0 := mirror_other (Ne.symm hk) _ z
  have e1 : r ≤ ((θ x - x) k).natAbs := by
    rw [Pi.sub_apply, t1]
    rcases he with rfl | rfl <;> omega
  have e2 : r ≤ ((x + axis r - x) 0).natAbs := by rw [Pi.sub_apply, hv0]; omega
  have e3 : r ≤ ((θ (x + axis r) - θ x) 0).natAbs := by
    by_cases hk : k = 0
    · subst hk
      rw [Pi.sub_apply, t1, t1, hv0]
      omega
    · rw [Pi.sub_apply, t2 hk, t2 hk, hv0]
      omega
  have e4 : r ≤ ((x + axis r - θ (x + axis r)) k).natAbs := by
    rw [Pi.sub_apply, t1]
    by_cases hk : k = 0
    · subst hk
      rw [hv0]
      rcases he with rfl | rfl <;> omega
    · rw [hvk hk]
      rcases he with rfl | rfl <;> omega
  have hsub (a b : Site) (l : Fin 3) : ((a - b) l).natAbs = ((b - a) l).natAbs := by
    simp only [Pi.sub_apply]
    omega
  have hs := (cross hij h {x} {θ x} x (θ (x + axis r)) (θ x) (x + axis r)).1
  have hs := le_of_sqrt (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))
    (mul_nonneg (hn _ _) (hn _ _)) hs
  let b := double i j ν (r / 64)
  let g := axial i j ν r
  have hb : 0 ≤ b := double_nonneg _
  have hg0 : 0 < g := axial_pos hij h (by omega)
  have hA : Growth.table i j ν (x ::ₘ θ (x + axis r) ::ₘ {x}) (θ x ::ₘ (x + axis r) ::ₘ {θ x}) =
      Growth.table i j ν ({x + axis r} + {θ x, θ x}) ({x, x} + {θ (x + axis r)}) := by
    rw [Growth.table_flip]
    congr 1
    · rw [Multiset.cons_swap]
      rfl
    · rw [Multiset.cons_swap, add_comm ({x, x} : Multiset Site)]
      rfl
  have h0 : Growth.table i j ν {x} {θ x} = axial i j ν (4 * r) := by
    rw [Growth.table_pair h.stationary]
    have hv : θ x - x = (4 * e * r) • (Normal.axis k).v := by
      change (Normal.axis k).mirror _ x - x = _
      rw [Normal.mirror, add_sub_cancel_left, Normal.axis_ht]
      congr 1
      ring
    rw [hv, (Axis.reading_one h i j).smul_axis]
    have : (4 * e * (r : ℤ)).natAbs = 4 * r := by rcases he with rfl | rfl <;> omega
    rw [this]
    rfl
  have hK : Growth.table i j ν (x ::ₘ {x}) (θ x ::ₘ {θ x}) ≤ b ^ 2 := by
    have := Growth.table_double (i := i) (j := j) h.stationary x (θ x)
    refine (this.trans_le (((Axis.reading_two h hij).le_coord _ k).trans
      ((Axis.reading_two h hij).antitone (e1.trans' (Nat.div_le_self r 64))))).trans_eq ?_
    exact (double_sq hij h _).symm
  have hF : Growth.table i j ν (θ (x + axis r) ::ₘ {x}) ((x + axis r) ::ₘ {θ x}) ≤ 4 * g ^ 2 := by
    refine (table_four_le hij h _ _ _ _).trans ?_
    have a1 := mul_le_mul (hco _ k e4) (hco _ k e1) (charge_nonneg h _) hg0.le
    have a2 := mul_le_mul (hco (θ x - θ (x + axis r)) 0 (by rw [hsub]; exact e3)) (hco _ 0 e2)
      (charge_nonneg h _) hg0.le
    change _ ≤ 4 * axial i j ν r ^ 2
    linarith only [a1, a2]
  have hT (y w z : Site) (hw : r ≤ radius (w - y)) (hz : r ≤ radius (z - y)) :
      Growth.triple i j ν y w z ≤ 44 * c * b * g := by
    rw [Growth.triple_translate h.stationary]
    refine (triple_chain hij h hr hc hg hw hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.sqrt_mul_self hg0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul (ha hw) (ha hz) (axial_nonneg h _) hg0.le)
  have h1 : Growth.table i j ν (x ::ₘ {x}) ((x + axis r) ::ₘ {θ x}) ≤ 44 * c * b * g :=
    hT x _ _ (hra _ 0 e2) (hra _ k e1)
  have h2 : Growth.table i j ν (θ (x + axis r) ::ₘ {x}) (θ x ::ₘ {θ x}) ≤ 44 * c * b * g := by
    rw [Growth.table_flip]
    exact hT (θ x) _ _ (hra _ 0 e3) (hra _ k (by rw [hsub]; exact e1))
  rw [hA, h0] at hs
  have h4 := axial_four hij h (by omega) hc hg
  have hAn := hn ({x + axis r} + {θ x, θ x}) ({x, x} + {θ (x + axis r)})
  generalize Growth.table i j ν ({x + axis r} + {θ x, θ x}) ({x, x} + {θ (x + axis r)}) = A at *
  change A ≤ 3880 * c ^ 6 * (b ^ 2 * g)
  have m1 := mul_le_mul hK hF (hn _ _) (sq_nonneg b)
  have m2 := mul_le_mul h1 h2 (hn _ _) (by positivity)
  have m3 : A * g ≤ c ^ 4 * (A * axial i j ν (4 * r)) := by
    have := mul_le_mul_of_nonneg_left h4 hAn
    linarith only [this]
  have m4 : A * axial i j ν (4 * r) ≤ 3880 * c ^ 2 * (b ^ 2 * g ^ 2) := by
    have : 8 * (b ^ 2 * g ^ 2) ≤ 8 * (c ^ 2 * (b ^ 2 * g ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc))
        (by norm_num)
    linarith only [hs, m1, m2, this]
  refine le_of_mul_le_mul_right (m3.trans ((mul_le_mul_of_nonneg_left m4 (by positivity)).trans_eq
    ?_)) hg0
  ring

/-- Two double labels with their auxiliary labels, tensorhardy.md (9). -/
theorem couple {s : ℕ} (hr : 64 ≤ r) (hs : 64 ≤ s) (hc : 1 ≤ c)
    (hgr : axial i j ν (r / 16) ≤ c * axial i j ν r)
    (hgs : axial i j ν (s / 16) ≤ c * axial i j ν s) {x y : Site}
    (hxr : 64 * r ≤ radius (x - y)) (hxs : 64 * s ≤ radius (x - y)) :
    Growth.table i j ν {x, x, y + axis s} {x + axis r, y, y} ≤
      3880 * c ^ 6 * (double i j ν (r / 64) * double i j ν (s / 64) *
        √(axial i j ν r * axial i j ν s)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => ((x - y) k).natAbs)
    Finset.univ_nonempty
  have hrad : radius (x - y) = ((x - y) k).natAbs := le_antisymm
    (Growth.radius_le_iff.mpr fun l => hk l (Finset.mem_univ _)) (Growth.coord_le _ k)
  rw [hrad, Pi.sub_apply] at hxr hxs
  have hax (t : ℕ) : 0 ≤ axis t k ∧ axis t k ≤ t := by
    by_cases h0 : k = 0
    · subst h0
      simp [axis]
    · simp [axis, Pi.single_eq_of_ne h0]
  have hht (z : Site) : (Normal.axis k).ht z = 2 * z k := Normal.axis_ht k z
  have hn := nonneg hij h
  have hgr0 := axial_nonneg (i := i) (j := j) h r
  have hgs0 := axial_nonneg (i := i) (j := j) h s
  have hbr := double_nonneg (i := i) (j := j) (ν := ν) (r / 64)
  have hbs := double_nonneg (i := i) (j := j) (ν := ν) (s / 64)
  have fin {A X Y : ℝ} (h1 : A ^ 2 ≤ X * Y) (hX0 : 0 ≤ X)
      (hX : X ≤ 3880 * c ^ 6 * (double i j ν (r / 64) ^ 2 * axial i j ν r)) (hY0 : 0 ≤ Y)
      (hY : Y ≤ 3880 * c ^ 6 * (double i j ν (s / 64) ^ 2 * axial i j ν s)) :
      A ≤ 3880 * c ^ 6 * (double i j ν (r / 64) * double i j ν (s / 64) *
        √(axial i j ν r * axial i j ν s)) := by
    refine (abs_le_of_sq_le_sq' ((h1.trans (mul_le_mul hX hY hY0 (hX0.trans hX))).trans_eq ?_)
      (by positivity)).2
    rw [mul_pow, mul_pow _ (√_), Real.sq_sqrt (mul_nonneg hgr0 hgs0)]
    ring
  have hxy : ({x, x, y + axis s} : Multiset Site) = {y + axis s} + {x, x} := by
    rw [add_comm ({y + axis s} : Multiset Site)]
    rfl
  have hyx : ({x + axis r, y, y} : Multiset Site) = {y, y} + {x + axis r} := by
    rw [add_comm ({y, y} : Multiset Site)]
    rfl
  have h1r := hax r
  have h1s := hax s
  rcases le_total (x k) (y k) with hle | hle
  · have hm := Growth.table_mirror (P := {y + axis s}) (M := {y, y}) (P' := {x + axis r})
      (M' := {x, x}) (J := 2 * y k + 4 * (-1) * s) (K := 2 * x k + 4 * 1 * r) h hij
      (Normal.axis k) (by omega) (by simp) (by simp)
      (by simp [hht]; omega) (by simp [hht]; omega)
    rw [← hxy, ← hyx, mul_comm] at hm
    exact fin hm (hn _ _) (half_norm hij h hr hc hgr x k (.inl rfl)) (hn _ _)
      (half_norm hij h hs hc hgs y k (.inr rfl))
  · have hm := Growth.table_mirror (P := {x + axis r}) (M := {x, x}) (P' := {y + axis s})
      (M' := {y, y}) (J := 2 * x k + 4 * (-1) * r) (K := 2 * y k + 4 * 1 * s) h hij
      (Normal.axis k) (by omega) (by simp) (by simp)
      (by simp [hht]; omega) (by simp [hht]; omega)
    rw [add_comm ({x + axis r} : Multiset Site), ← hyx, add_comm ({x, x} : Multiset Site),
      ← hxy, Growth.table_flip] at hm
    exact fin hm (hn _ _) (half_norm hij h hr hc hgr x k (.inr rfl)) (hn _ _)
      (half_norm hij h hs hc hgs y k (.inl rfl))

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
