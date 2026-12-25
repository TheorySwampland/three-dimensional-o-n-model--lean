module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact

/-! One double label against an ordinary one and the axis points of the same
distance, large-charge/tensorhardy.md, first part of the proof of (8). The double
label is separated by a coordinate plane from a label and the axis point nearest
to it, and by a face-diagonal plane from two orthogonal axis points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal signedPermutation)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Two positive and two negative labels without background. -/
theorem Exchange.quad_le (e : Exchange i j ν) (p : Profile i j ν) (a b c d : Site) :
    table i j ν {a, b} {c, d} ≤ 2 * (charge i j 1 ν (c - a) * charge i j 1 ν (d - b)) +
      2 * (charge i j 1 ν (d - a) * charge i j 1 ν (c - b)) := by
  have h : √(table i j ν {a, b} {c, d} * table i j ν 0 0) ≤
      √(table i j ν {a} {c} * table i j ν {b} {d}) +
      √(table i j ν {a} {d} * table i j ν {b} {c}) := e.cross 0 0 a b c d
  have hn := p.charge_nonneg
  simp only [p.empty, mul_one, p.one] at h
  exact le_of_sqrt (p.nonneg _ _) (mul_nonneg (hn _) (hn _)) (mul_nonneg (hn _) (hn _)) h

theorem Profile.le_coord (p : Profile i j ν) {x : Site} {m : ℕ} (a : Fin 3)
    (h : m ≤ (x a).natAbs) : charge i j 1 ν x ≤ axial i j ν m :=
  (p.axis_le x).trans (p.anti (h.trans (coord_le x a)))

theorem Exchange.quad_bound (e : Exchange i j ν) (p : Profile i j ν) {a b c d : Site} {A : ℝ}
    (h₁ : charge i j 1 ν (c - a) ≤ A) (h₂ : charge i j 1 ν (d - b) ≤ A)
    (h₃ : charge i j 1 ν (d - a) ≤ A) (h₄ : charge i j 1 ν (c - b) ≤ A) :
    table i j ν {a, b} {c, d} ≤ 4 * A ^ 2 := by
  have hn := p.charge_nonneg
  have h₅ := mul_le_mul h₁ h₂ (hn _) ((hn _).trans h₁)
  have h₆ := mul_le_mul h₃ h₄ (hn _) ((hn _).trans h₃)
  linarith [e.quad_le p a b c d]

/-- A label against the axis point of its largest coordinate. -/
private theorem leg_axis (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) {r : ℕ}
    {u : Site} (hu : u 0 = radius u) (hr : r ≤ radius u) :
    triple i j ν 0 u (axis r) ≤
      2 * double i j ν r * (√(axial i j ν (radius u)) * √(axial i j ν r)) := by
  have p := profile h hij
  have h0 : axis r 0 = r := by simp [axis]
  have ht := triple_mirror (K := r) h hij (Normal.axis 0) (Int.natCast_nonneg r) (u := u)
    (v := axis r) (by rw [Normal.axis_ht]; omega) (by rw [Normal.axis_ht]; omega)
  have hm (x : Site) : (Normal.axis 0).mirror r x 0 = r - x 0 := by
    have := congrFun (axis_displacement x 0 r) 0
    rw [Pi.sub_apply, Pi.single_eq_same] at this
    omega
  rw [axis_mirror_zero, charge_single h, Int.natAbs_natCast, ← double_sq h hij] at ht
  have hq : table i j ν {(Normal.axis 0).mirror r u, (Normal.axis 0).mirror r (axis r)}
      {u, axis r} ≤ 4 * (axial i j ν (radius u) * axial i j ν r) := by
    rw [table_flip]
    refine (e.quad_le p _ _ _ _).trans ?_
    have hn := p.charge_nonneg
    have h₁ : charge i j 1 ν ((Normal.axis 0).mirror r (axis r) - axis r) ≤ axial i j ν r :=
      p.le_coord 0 (by rw [Pi.sub_apply, hm, h0]; omega)
    have h₂ : charge i j 1 ν ((Normal.axis 0).mirror r u - u) ≤ axial i j ν (radius u) :=
      p.le_coord 0 (by rw [Pi.sub_apply, hm]; omega)
    have h₃ : charge i j 1 ν ((Normal.axis 0).mirror r u - axis r) ≤ axial i j ν (radius u) :=
      p.le_coord 0 (by rw [Pi.sub_apply, hm, h0]; omega)
    have h₄ : charge i j 1 ν ((Normal.axis 0).mirror r (axis r) - u) ≤ axial i j ν (radius u) :=
      p.le_coord 0 (by rw [Pi.sub_apply, hm, h0]; omega)
    have h₅ := mul_le_mul h₂ h₁ (hn _) (p.pos _).le
    have h₆ := mul_le_mul h₄ (h₃.trans (p.anti hr)) (hn _) (p.pos _).le
    linarith
  have hA := (p.pos (radius u)).le
  have hB := (p.pos r).le
  refine le_of_sq_le_sq (ht.trans ((mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans_eq ?_))
    (by have := (p.double_pos r).le; positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  ring

/-- The six axis points at distance `r`. -/
def tip (r : ℕ) (p : Site) : Prop := ∃ (a : Fin 3) (t : ℤ), t.natAbs = r ∧ p = Pi.single a t

theorem exists_leg (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) {r : ℕ}
    {u : Site} (hr : r ≤ radius u) : ∃ p, tip r p ∧ triple i j ν 0 u p ≤
      2 * double i j ν r * (√(axial i j ν (radius u)) * √(axial i j ν r)) := by
  obtain ⟨a, ha⟩ := exists_coord u
  let s : ℤ := if 0 ≤ u a then 1 else -1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have hsu : s * u a = radius u := by rw [← ha]; unfold s; split <;> omega
  let S := signedPermutation (Equiv.swap 0 a) fun _ => s
  have hS (b) : S u b = s * u (Equiv.swap 0 a b) := rfl
  have hn : ‖S u‖ = ‖u‖ := by
    have hi := QFTInfra.LatticeMaximalCorrelation.signedPermutation_isometry (Equiv.swap 0 a)
      (fun _ => s) fun _ => hs
    have h0 : S 0 = 0 := by ext; simp [S, signedPermutation]
    have := hi.dist_eq u 0
    change dist (S u) (S 0) = _ at this
    rwa [h0, dist_zero_right, dist_zero_right] at this
  have hru : radius (S u) = radius u := by
    have : (radius (S u) : ℝ) = radius u := by rw [radius_cast, radius_cast, hn]
    exact_mod_cast this
  have hp : S (Pi.single a (s * r)) = axis r := by
    funext b
    change s * (Pi.single a (s * r) : Site) (Equiv.swap 0 a b) = _
    by_cases hb : b = 0
    · subst b
      rw [Equiv.swap_apply_left, Pi.single_eq_same, axis, Pi.single_eq_same]
      rcases hs with hs | hs <;> rw [hs] <;> ring
    · have hj : Equiv.swap 0 a b ≠ a :=
        fun e => hb ((Equiv.swap 0 a).injective (e.trans (Equiv.swap_apply_left 0 a).symm))
      rw [Pi.single_eq_of_ne hj, axis, Pi.single_eq_of_ne hb, mul_zero]
  refine ⟨Pi.single a (s * r), ⟨a, _, by rcases hs with hs | hs <;> rw [hs] <;> omega, rfl⟩, ?_⟩
  have ht := leg_axis h hij e (r := r) (u := S u)
    (by rw [hS, Equiv.swap_apply_left, hsu, hru]) (hru.symm ▸ hr)
  rwa [hru, ← hp, triple_symm h _ fun _ => hs] at ht

theorem tip_charge (h : BoundaryState β ν) {r : ℕ} {p : Site} (hp : tip r p) (k : ℕ) :
    charge i j k ν p = charge i j k ν (axis r) := by
  obtain ⟨a, t, ht, rfl⟩ := hp
  rw [charge_single h, ht]

private theorem tip_self (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) {r : ℕ}
    {p : Site} (hp : tip r p) :
    triple i j ν 0 p p ≤ 2 * (double i j ν (r / 64) * axial i j ν r) := by
  have q := profile h hij
  have h4 := e.triple_le q 0 p p
  rw [sub_zero, tip_charge h hp] at h4
  change _ ≤ 4 * (axial i j ν r * axial i j ν r) at h4
  rw [triple, table_double h.stationary, sub_zero, tip_charge h hp, ← double_sq h hij] at h4 ⊢
  have hA := q.pos r
  have hb := q.double_pos r
  have hb' := q.double_anti (Nat.div_le_self r 64)
  have hd : double i j ν r ≤ 2 * axial i j ν r := by
    refine le_of_sq_le_sq (h4.trans_eq (by ring)) (by linarith)
  calc double i j ν r ^ 2 = double i j ν r * double i j ν r := sq _
    _ ≤ double i j ν (r / 64) * (2 * axial i j ν r) :=
      mul_le_mul hb' hd hb.le (hb.le.trans hb')
    _ = _ := by ring

/-- Two orthogonal axis points and a face-diagonal plane. -/
private theorem tip_cross (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) {r : ℕ}
    {c : ℝ} (hc : axial i j ν (r / 16) ≤ c * axial i j ν r) {a b : Fin 3} (hab : a ≠ b)
    {t : ℤ} (ht : t.natAbs = r) :
    triple i j ν 0 (Pi.single a (r : ℤ)) (Pi.single b t) ≤
      2 * c * (double i j ν (r / 64) * axial i j ν r) := by
  have q := profile h hij
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε * t = r := by
    rcases le_total 0 t with h0 | h0
    · exact ⟨1, .inl rfl, by omega⟩
    · exact ⟨-1, .inr rfl, by omega⟩
  let n := Normal.diag a b hab ε hε
  let K : ℤ := (r / 2 : ℕ)
  let u : Site := Pi.single a (r : ℤ)
  let v : Site := Pi.single b t
  have hu : n.ht u = r := by simp [n, u, hab.symm]
  have hv : n.ht v = r := by simp [n, v, hab, hεt]
  have hK : 0 ≤ K := Int.natCast_nonneg _
  have hKr : 2 * K ≤ r := by unfold K; omega
  have hva : n.v a = 1 := by simp [n, hab]
  have hua : u a = r := by simp [u]
  have hvb : v a = 0 := by simp [v, hab]
  have hmu : n.mirror K u a = K := by
    change u a + (K - n.ht u) * n.v a = K
    rw [hu, hva, hua]; ring
  have hmv : n.mirror K v a = K - r := by
    change v a + (K - n.ht v) * n.v a = K - r
    rw [hv, hva, hvb]; ring
  have hm0 : n.mirror K 0 a = K := by
    change (0 : ℤ) + (K - n.ht 0) * n.v a = K
    rw [map_zero, hva]; ring
  have hm := triple_mirror h hij n hK (u := u) (v := v) (by omega) (by omega)
  have hg {x : Site} (hx : r / 2 ≤ (x a).natAbs) : charge i j 1 ν x ≤ axial i j ν (r / 16) :=
    (q.le_coord a hx).trans (q.anti (by omega))
  have hq : table i j ν {n.mirror K u, n.mirror K v} {u, v} ≤ 4 * axial i j ν (r / 16) ^ 2 := by
    refine e.quad_bound q (hg ?_) (hg ?_) (hg ?_) (hg ?_) <;>
      simp only [Pi.sub_apply, hmu, hmv, hua, hvb] <;> omega
  have hk : charge i j 2 ν (n.mirror K 0) ≤ double i j ν (r / 64) ^ 2 := by
    rw [double_sq h hij]
    refine (charge_le_axis h hij two_ne_zero _).trans (charge_anti h hij two_ne_zero ?_)
    have := coord_le (n.mirror K 0) a
    rw [hm0] at this
    omega
  have hB := q.double_pos (r / 64)
  have hA := q.pos (r / 16)
  refine (le_of_sq_le_sq (b := 2 * axial i j ν (r / 16) * double i j ν (r / 64)) ?_
    (by positivity)).trans ?_
  · refine (hm.trans (mul_le_mul hq hk (charge_nonneg h hij 2 _) (by positivity))).trans_eq ?_
    ring
  · have := mul_le_mul_of_nonneg_right hc hB.le
    linarith

private theorem tip_orthogonal (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) {r : ℕ}
    {c : ℝ} (hc : axial i j ν (r / 16) ≤ c * axial i j ν r) {a b : Fin 3} (hab : a ≠ b)
    {s t : ℤ} (hs : s.natAbs = r) (ht : t.natAbs = r) :
    triple i j ν 0 (Pi.single a s) (Pi.single b t) ≤
      2 * c * (double i j ν (r / 64) * axial i j ν r) := by
  rcases Int.natAbs_eq s with h0 | h0
  · rw [h0, hs]
    exact tip_cross h hij e hc hab ht
  · have hn (x : Site) : signedPermutation 1 (fun _ => -1) x = -x := by
      funext l; simp [signedPermutation]
    rw [← triple_symm h 1 (ε := fun _ => -1) (fun _ => .inr rfl), hn, hn, ← Pi.single_neg,
      ← Pi.single_neg, h0, neg_neg, hs]
    exact tip_cross h hij e hc hab (by omega)

theorem tip_le (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) {r : ℕ}
    {c : ℝ} (hc1 : 1 ≤ c) (hc : axial i j ν (r / 16) ≤ c * axial i j ν r) {p q : Site}
    (hp : tip r p) (hq : tip r q) :
    triple i j ν 0 p q ≤ 8 * c * (double i j ν (r / 64) * axial i j ν r) := by
  have P := profile h hij
  have hB := P.double_pos (r / 64)
  have hA := P.pos r
  have hX : 0 < double i j ν (r / 64) * axial i j ν r := mul_pos hB hA
  have hc0 : 0 < c := by linarith
  have hw : 2 * c * (double i j ν (r / 64) * axial i j ν r) ≤
      8 * c * (double i j ν (r / 64) * axial i j ν r) := by gcongr; norm_num
  obtain ⟨a, s, hs, rfl⟩ := hp
  obtain ⟨b, t, ht, rfl⟩ := hq
  by_cases hab : a = b
  swap
  · exact (tip_orthogonal h hij e hc hab hs ht).trans hw
  subst b
  obtain ⟨d, hd⟩ : ∃ d : Fin 3, a ≠ d := by
    obtain ⟨d, hd⟩ := exists_ne a
    exact ⟨d, hd.symm⟩
  have hy : tip r (Pi.single d (r : ℤ)) := ⟨d, r, Int.natAbs_natCast r, rfl⟩
  have hr := e.triangle P 0 (Pi.single a s) (Pi.single a t) (Pi.single d (r : ℤ))
  simp only [sub_zero, tip_charge h ⟨a, s, hs, rfl⟩, tip_charge h ⟨a, t, ht, rfl⟩,
    tip_charge h hy] at hr
  have h₁ := tip_orthogonal h hij e hc hd hs (Int.natAbs_natCast r)
  have h₂ := tip_orthogonal h hij e hc hd ht (Int.natAbs_natCast r)
  change axial i j ν r * _ ≤ 2 * (axial i j ν r * _) + 2 * (axial i j ν r * _) at hr
  refine le_of_mul_le_mul_left (hr.trans ?_) hA
  have h₃ := mul_le_mul_of_nonneg_left h₁ hA.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hA.le
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
