module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Average

/-! A linear functional of the radius and the moves at one site. It reads the
derivative in the radius minus the moves across the edges, and it is bounded
by one radius integral with one move in each direction across every edge,
uniform-phase-diagram/arm/diagonal.md, (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

/-- The weight of the test is `u ^ 2 * (1 - u) ^ 2`, and this is minus its derivative divided by
`u`. -/
def tilt : C(ℝ, ℝ) := ⟨fun u => -2 * ((1 - u) * (1 - 2 * u)), by fun_prop⟩

/-- Minus one half of the weight divided by `u`. -/
def half : C(ℝ, ℝ) := ⟨fun u => -(1 / 2) * (u * (1 - u) ^ 2), by fun_prop⟩

theorem tilt_apply (u : ℝ) : tilt u = -2 * ((1 - u) * (1 - 2 * u)) := rfl

theorem half_apply (u : ℝ) : half u = -(1 / 2) * (u * (1 - u) ^ 2) := rfl

theorem abs_tilt_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : |tilt u| ≤ 2 := by
  rw [tilt_apply, abs_le]
  constructor <;> nlinarith only [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]

theorem abs_half_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : |half u| ≤ 1 / 2 := by
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h2 : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu.1 (sq_nonneg _)
  have h3 : u * (1 - u) ^ 2 ≤ 1 := by
    have h4 : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ h1 (by linarith only [hu.1])
    exact (mul_le_mul hu.2 h4 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [half_apply, abs_le]
  constructor <;> linarith only [h2, h3]

variable {V : Type} [DecidableEq V]

/-- The identity as a weight. -/
def unit : C(ℝ, ℝ) := ContinuousMap.id ℝ

variable [Fintype V] (B : V → V → ℝ) (g : V)

/-- The neighbours of a site other than the site of the field. -/
def near (i : V) : Finset V := Finset.univ.filter fun y => y ≠ g ∧ B i y ≠ 0

/-- Both directions of all edges at a site. -/
def ring (i : V) : Finset (V × V) :=
  (near B g i).image (fun y => (i, y)) ∪ (near B g i).image fun y => (y, i)

/-- The strength of an edge at the given radii. -/
def edge (i y : V) : Field V := fun _ =>
  ⟨fun R => B i y * (R i * R y), by fun_prop⟩

/-- The test functional at one site. -/
def probe (i : V) : Module.End ℝ (Field V) :=
  dilate i 0 (unit * tilt) + ∑ y ∈ near B g i, times (edge B i y) *
    (dilate i (hop i y) (unit * half) + dilate i (hop y i) (unit * half))

/-- One radius integral and all moves across the edges at a site. -/
def block (i : V) : Word V := rad i * ∏ p ∈ ring B g i, move p.1 p.2

/-- The square of a radius. -/
def sqr (i : V) : Field V := fun _ => ⟨fun R => R i ^ 2, by fun_prop⟩

/-- The total charge of a set of moves. -/
def total (D : Finset (V × V)) : V → ℤ := ∑ p ∈ D, hop p.1 p.2

/-- The coefficient of the test for a set of moves. -/
def coef (i : V) (D : Finset (V × V)) (u : ℝ) : Field V := fun r =>
  ⟨fun R => (if D = ∅ then tilt u else 0) + ∑ y ∈ near B g i,
    ((if D = {(i, y)} then half u * edge B i y r R else 0) +
      if D = {(y, i)} then half u * edge B i y r R else 0),
    continuous_const.add (continuous_finsetSum _ fun y _ => by
      refine Continuous.add ?_ ?_ <;> split_ifs
      · exact continuous_const.mul (edge B i y r).continuous
      · exact continuous_const
      · exact continuous_const.mul (edge B i y r).continuous
      · exact continuous_const)⟩

variable {B g}

theorem averages_probe (i : V) : Averages (probe B g i) :=
  (Averages.dilate i 0 _).add (Averages.sum _ fun _ _ => (Averages.times _).mul
    ((Averages.dilate i _ _).add (Averages.dilate i _ _)))

omit [Fintype V] in
theorem act_moves (P : Finset (V × V)) (F : Field V) :
    act (∏ p ∈ P, move p.1 p.2) F = ∑ D ∈ P.powerset, shift (total D) F := by
  have h1 (D : Finset (V × V)) : act (∏ p ∈ D, (MvPolynomial.X (.inr p) : Word V)) =
      shift (total D) := by
    induction D using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one]
      refine LinearMap.ext fun F => funext fun r => ?_
      rw [shift_apply, total, Finset.sum_empty, add_zero]
      rfl
    | insert p D hp ih =>
      rw [Finset.prod_insert hp, map_mul, act_X, ih]
      refine LinearMap.ext fun F => funext fun r => ?_
      change F (r + hop p.1 p.2 + total D) = F (r + total (insert p D))
      rw [total, total, Finset.sum_insert hp, add_assoc]
  have h2 : (∏ p ∈ P, move p.1 p.2 : Word V) = ∑ D ∈ P.powerset, ∏ p ∈ D, MvPolynomial.X (.inr p) :=
    Finset.prod_one_add P
  rw [h2, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun D _ => by rw [h1]

theorem act_block (i : V) (F : Field V) : act (block B g i) F =
    sqr i * ∑ D ∈ (ring B g i).powerset, dilate i (total D) unit F := by
  rw [block, map_mul]
  change act (rad i) (act (∏ p ∈ ring B g i, move p.1 p.2) F) = _
  rw [act_moves, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [act_rad]
  funext r
  ext R
  change ∫ s in (0 : ℝ)..R i, s * F (r + total D) (update R i s) =
    R i ^ 2 * ∫ u in (0 : ℝ)..1, u * F (r + total D) (update R i (R i * u))
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun s => s * F (r + total D) (update R i s)) (R i)
  rw [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h, sq, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => mul_assoc _ _ _

theorem pair_mem_ring {i y : V} (hy : y ∈ near B g i) :
    ({(i, y)} : Finset (V × V)) ∈ (ring B g i).powerset ∧
      ({(y, i)} : Finset (V × V)) ∈ (ring B g i).powerset := by
  simp only [Finset.mem_powerset, Finset.singleton_subset_iff, ring, Finset.mem_union,
    Finset.mem_image]
  exact ⟨Or.inl ⟨y, hy, rfl⟩, Or.inr ⟨y, hy, rfl⟩⟩

/-- Sums against the coefficients of the test. -/
theorem sum_coef (i : V) (u : ℝ) (r : V → ℤ) (R : V → ℝ) (G : Finset (V × V) → ℝ) :
    ∑ D ∈ (ring B g i).powerset, coef B g i D u r R * G D =
      tilt u * G ∅ + ∑ y ∈ near B g i, half u * edge B i y r R * (G {(i, y)} + G {(y, i)}) := by
  have h1 (D : Finset (V × V)) : coef B g i D u r R * G D =
      (if D = ∅ then tilt u * G D else 0) + ∑ y ∈ near B g i,
        ((if D = {(i, y)} then half u * edge B i y r R * G D else 0) +
          if D = {(y, i)} then half u * edge B i y r R * G D else 0) := by
    change ((if D = ∅ then tilt u else 0) + ∑ y ∈ near B g i,
      ((if D = {(i, y)} then half u * edge B i y r R else 0) +
        if D = {(y, i)} then half u * edge B i y r R else 0)) * G D = _
    simp only [add_mul, Finset.sum_mul, ite_mul, zero_mul]
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.empty_mem_powerset _),
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (pair_mem_ring hy).1, ite_eq_left (pair_mem_ring hy).2]
  ring

theorem probe_apply (i : V) (F : Field V) (r : V → ℤ) (R : V → ℝ) :
    probe B g i F r R = ∫ u in (0 : ℝ)..1, u * ∑ D ∈ (ring B g i).powerset,
      coef B g i D u r R * freeze i u (total D) F r R := by
  let Φ (e : V → ℤ) (m : C(ℝ, ℝ)) (u : ℝ) : ℝ :=
    (unit * m) u * F (r + e) (update R i (R i * u))
  have hc (e : V → ℤ) (m : C(ℝ, ℝ)) : Continuous (Φ e m) :=
    (sweep i e (unit * m) F r).continuous.comp (continuous_id.prodMk continuous_const)
  let G (y : V) (u : ℝ) : ℝ :=
    edge B i y r R * (Φ (hop i y) half u + Φ (hop y i) half u)
  have hG (y : V) : Continuous (G y) := continuous_const.mul ((hc _ _).add (hc _ _))
  have h2 (u : ℝ) : u * ∑ D ∈ (ring B g i).powerset,
      coef B g i D u r R * freeze i u (total D) F r R = Φ 0 tilt u + ∑ y ∈ near B g i, G y u := by
    rw [sum_coef, mul_add, Finset.mul_sum]
    simp only [freeze_apply, total, Finset.sum_empty, Finset.sum_singleton]
    congr 1
    · exact (mul_assoc _ _ _).symm
    · refine Finset.sum_congr rfl fun y _ => ?_
      change u * (half u * edge B i y r R * _) = edge B i y r R * (u * half u * _ + u * half u * _)
      ring
  have h3 : ∫ u in (0 : ℝ)..1, (Φ 0 tilt u + ∑ y ∈ near B g i, G y u) =
      (∫ u in (0 : ℝ)..1, Φ 0 tilt u) + ∑ y ∈ near B g i, ∫ u in (0 : ℝ)..1, G y u := by
    rw [← intervalIntegral.integral_finsetSum fun y _ => (hG y).intervalIntegrable _ _]
    exact intervalIntegral.integral_add ((hc _ _).intervalIntegrable _ _)
      ((continuous_finsetSum _ fun y _ => hG y).intervalIntegrable _ _)
  simp only [h2]
  rw [h3, probe, LinearMap.add_apply, LinearMap.sum_apply]
  change dilate i 0 (unit * tilt) F r R + (∑ y ∈ near B g i, (times (edge B i y) *
    (dilate i (hop i y) (unit * half) + dilate i (hop y i) (unit * half))) F) r R = _
  rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have h4 : ∫ u in (0 : ℝ)..1, G y u = edge B i y r R *
      ((∫ u in (0 : ℝ)..1, Φ (hop i y) half u) + ∫ u in (0 : ℝ)..1, Φ (hop y i) half u) := by
    rw [← intervalIntegral.integral_add ((hc _ _).intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_const_mul _ _
  rw [h4]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
