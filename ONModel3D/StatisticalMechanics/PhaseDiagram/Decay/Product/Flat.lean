module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Reflected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Comparable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Input

/-! The two windows of non-gaussianity/reconnect/product.md, (3): a shell at a
wide record of the second charge, and a small cube around the axis point at a
radius where the box sum of the first charge grows by a factor three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open Threshold (BoundaryState)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.Critical (slidingConstant slidingConstant_pos)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The cube of half-width `n` around the axis point at `S`. -/
def cube (S n : ℕ) : Finset Site := (box n).map (addLeftEmbedding (axis S))

theorem mem_cube {S n : ℕ} {w : Site} : w ∈ cube S n ↔ radius (w - axis S) ≤ n := by
  rw [cube, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using mem_box.mp hx
  · exact fun hw => ⟨w - axis S, mem_box.mpr hw, by simp⟩

theorem card_cube (S n : ℕ) : (cube S n).card = (2 * n + 1) ^ 3 := by
  rw [cube, Finset.card_map, card_box]

theorem cube_nonempty (S n : ℕ) : (cube S n).Nonempty :=
  Finset.card_pos.mp (by rw [card_cube]; positivity)

theorem cube_coord {S n : ℕ} {w : Site} (hw : w ∈ cube S n) : (S : ℤ) - n ≤ w 0 := by
  have h := (Growth.coord_le (w - axis S) 0).trans (mem_cube.mp hw)
  have he : axis S 0 = (S : ℤ) := by simp [axis]
  rw [Pi.sub_apply, he] at h
  omega

/-- Inside the outer cube the triple is at most the product of the two charges. -/
theorem triple_cube (hij : i ≠ j) (h : BoundaryState β ν) {m n : ℕ} (hn : n ≤ 2 * m) {u v : Site}
    (hu : u ∈ cube (8 * m) n) (hv : v ∈ cube (8 * m) n) :
    Growth.triple i j ν 0 u v ≤ 2 * double i j ν (8 * m) * axial i j ν m := by
  have hg := axial_nonneg (i := i) (j := j) h
  have ha := axial_anti (i := i) (j := j) h
  have cu := cube_coord hu
  have cv := cube_coord hv
  push_cast at cu cv
  have hht (x : Site) : (Normal.axis 0).ht x = 2 * x 0 := Normal.axis_ht 0 x
  have hm (x y : Site) : ((Normal.axis 0).mirror ((8 * m : ℕ) : ℤ) x - y) 0 =
      8 * m - x 0 - y 0 := by
    rw [Pi.sub_apply, mirror_same]
    push_cast
    ring
  have hs (x : Site) (hx : 8 * (m : ℤ) - n ≤ x 0) :
      charge i j 1 ν ((((8 * m : ℕ) : ℤ) - (Normal.axis 0).ht x) • (Normal.axis 0).v) ≤
        √(axial i j ν m) ^ 2 := by
    rw [Real.sq_sqrt (hg _), (Axis.reading_one h i j).smul_axis, hht]
    exact ha (by push_cast; omega)
  have ht := triple_le_of hij h (Normal.axis 0) (m := 8 * m) (u := u) (v := v)
    (p := √(axial i j ν m)) (q := √(axial i j ν m)) (by rw [hht]; push_cast; omega)
    (by rw [hht]; push_cast; omega) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hs u cu) (hs v cv)
    (by
      rw [Real.sq_sqrt (hg _)]
      refine mul_le_mul ((charge_le_coord h _ 0).trans (ha ?_))
        ((charge_le_coord h _ 0).trans (ha ?_)) (charge_nonneg h _) (hg _)
      · rw [hm]; omega
      · rw [hm]; omega)
  rwa [Real.mul_self_sqrt (hg _)] at ht

/-- The shell at a wide record: size of the first charge and of the triple. -/
theorem shell_bound (hij : i ≠ j) (h : BoundaryState β ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (C₀ : ℝ) {a : ℝ}
    (ha : 0 < a) (L : ℕ) : ∃ (K : ℝ) (R₀ : ℕ), 1 ≤ K ∧ 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R →
        (∀ u ∈ Tensor.shell a L R, charge i j 1 ν u ≤ K * axial i j ν R) ∧
        ∀ u ∈ Tensor.shell a L R, ∀ v ∈ Tensor.shell a L R,
          Growth.triple i j ν 0 u v ≤ 44 * K ^ 3 * (double i j ν R * axial i j ν R) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / a)
  have hm0 : (0 : ℝ) < m := (one_div_pos.mpr ha).trans hm
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hm0
  have hma : 1 ≤ a * m := by
    rw [div_lt_iff₀ ha] at hm
    linarith only [hm]
  obtain ⟨K, R₀, hK, hR₀, hc⟩ := Growth.comparable (exchange hij h) (reflected hij h)
    (Growth.profile h hij) hρ C₀ (256 * m)
  refine ⟨K, max R₀ (64 * m), hK, hR₀.trans (le_max_left _ _), fun R hR hrec => ?_⟩
  have hR1 := (le_max_left _ _).trans hR
  have hR2 := (le_max_right _ _).trans hR
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hg := axial_nonneg (i := i) (j := j) h
  have hb := double_nonneg (i := i) (j := j) (ν := ν)
  let t := R / m
  have ht64 : 64 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr hR2
  have htR : t ≤ R := Nat.div_le_self _ _
  have hRt : R ≤ 2 * (m * t) := by
    have h1 := Nat.div_add_mod R m
    have h2 := Nat.mod_lt R (show 0 < m by omega)
    have h3 : m * 1 ≤ m * t := Nat.mul_le_mul_left m (by omega)
    change m * t + R % m = R at h1
    omega
  have hbig (s : ℕ) (hs : t ≤ 128 * s) : R ≤ 256 * m * s := by
    have := Nat.mul_le_mul_left m hs
    calc R ≤ 2 * (m * t) := hRt
      _ ≤ 2 * (m * (128 * s)) := Nat.mul_le_mul_left 2 this
      _ = _ := by ring
  have hsmall (s : ℕ) (hs : s ≤ R) : s ≤ 256 * m * R :=
    hs.trans (Nat.le_mul_of_pos_left R (by omega))
  have h16 := (hc R hR1 hrec (t / 16) (hbig _ (by omega)) (hsmall _ (by omega))).1
  have h64 := (hc R hR1 hrec (t / 64) (hbig _ (by omega)) (hsmall _ (by omega))).2.2.1
  have htg : axial i j ν t ≤ K * axial i j ν R := (axial_anti h (by omega)).trans h16
  have hdouble : axial i j ν (t / 16) ≤ K * axial i j ν t :=
    h16.trans (mul_le_mul_of_nonneg_left (axial_anti h htR) hK0)
  have hrad (u : Site) (hu : u ∈ Tensor.shell a L R) : t ≤ radius u := by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 : (t : ℝ) ≤ a * R := by
      refine (Nat.cast_div_le (α := ℝ)).trans ?_
      rw [div_le_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left hma (Nat.cast_nonneg (α := ℝ) R)
      linarith only [this]
    exact_mod_cast h2.trans h1
  refine ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
  · exact ((Axis.reading_one h i j).le_axis (Growth.radius_cast u).le).trans
      ((axial_anti h (hrad u hu)).trans htg)
  · refine (triple_chain hij h ht64 hK hdouble (hrad u hu) (hrad v hv)).trans ?_
    have h1 : √(axial i j ν (radius u) * axial i j ν (radius v)) ≤ K * axial i j ν R := by
      refine (Real.sqrt_le_sqrt (mul_le_mul (axial_anti h (hrad u hu)) (axial_anti h (hrad v hv))
        (hg _) (hg _))).trans ?_
      rw [Real.sqrt_mul_self (hg _)]
      exact htg
    calc 44 * K * double i j ν (t / 64) * √(axial i j ν (radius u) * axial i j ν (radius v))
        ≤ 44 * K * (K * double i j ν R) * (K * axial i j ν R) := by
          have := hg R
          have := hb R
          gcongr
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
