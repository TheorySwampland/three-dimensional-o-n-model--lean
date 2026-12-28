module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Count

/-!
# The box around one of the two spins

At a high resolution the box contains the cell of the point in front of the
mirror, away from its boundary. It contains neither the mirror image nor any
site of the far source.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (M)
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Finset (Icc)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b : ℕ} {η : ℝ} {r h : ℕ → ℕ}
  {A : ℕ → ℝ} {p : Point 2} {H : ℝ} {N n L l : ℕ}

theorem far_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b n h : ℕ) :
    Continuous (far ν a b n h) :=
  ((Displacement.Fold.both_positive ν (le_refl (3 * n)) (2 * a + 1) (2 * b + 1)).turn h).continuous

/-- The far source does not read the box. -/
theorem far_off (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) {h : ℕ}
    (hl : l + 6 * n < 2 * h) :
    DependsOn (far ν a b n h) {u | angle L l u = 0} := by
  intro σ τ hs
  refine (odds_local ν a b n).depends fun v hv => hs (axisReflection 2 (2 * h) v) ?_
  refine angle_out fun hm => ?_
  have h₁ := (Finset.mem_Icc.mp (mem_body.mp hm).2.2).2
  have h₂ := ((box_mem_iff _ _).mp hv 2).2
  have h₃ : axisReflection 2 (2 * (h : ℤ)) v 2 = 2 * h - v 2 := Function.update_self _ _ _
  rw [h₃] at h₁
  push_cast at h₂
  omega

/-- The angle at the cell of the point and at its mirror image. -/
theorem angle_cell (hn : 0 < n) (h₀ : 2 * p 0 ≤ H) (h₁ : 2 * |p 1| ≤ H)
    (h₂ : 2 * |p 2| ≤ H) (hp' : 1 ≤ p 0 * n) (hH : 4 ≤ H * n) (hL : H * n < L + 1)
    (hl : H * n < l + 1) :
    angle L l (cell (mesh n) p) = 1 ∧ angle L l (M (cell (mesh n) p)) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a₀, b₀⟩ := Overlap.cell_bounds hn p 0
  have hx₀ : 0 < cell (mesh n) p 0 := by
    have : (0 : ℝ) < cell (mesh n) p 0 := by linarith
    exact_mod_cast this
  have hx₁ : cell (mesh n) p 0 < L := by
    have h₃ := mul_le_mul_of_nonneg_right h₀ hn'.le
    have : (cell (mesh n) p 0 : ℝ) < L := by linarith
    exact_mod_cast this
  have ht (k : Fin 3) (hk : 2 * |p k| ≤ H) : cell (mesh n) p k ∈ Icc (-(l : ℤ)) l := by
    obtain ⟨a₁, b₁⟩ := Overlap.cell_bounds hn p k
    have h₃ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self (p k))
      zero_le_two).trans hk) hn'.le
    have h₄ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (neg_abs_le (p k))
      zero_le_two)) hn'.le
    have h₅ := mul_le_mul_of_nonneg_right hk hn'.le
    rw [Finset.mem_Icc]
    constructor
    · have : -(l : ℝ) ≤ cell (mesh n) p k := by linarith
      exact_mod_cast this
    · have : (cell (mesh n) p k : ℝ) ≤ l := by linarith
      exact_mod_cast this
  constructor
  · change ramp L (cell (mesh n) p 0) * (plate l (cell (mesh n) p 1) *
      plate l (cell (mesh n) p 2)) = 1
    rw [plate, plate, ite_eq_left (ht 1 h₁), ite_eq_left (ht 2 h₂), ramp,
      ite_eq_right (by omega), ite_eq_left ⟨hx₀, hx₁⟩, one_mul, one_mul]
  · refine angle_out fun hm => ?_
    have h₃ := (Finset.mem_Icc.mp (mem_body.mp hm).1).1
    rw [Displacement.Fold.M_zero] at h₃
    omega

/-- The integer part of a multiple of the resolution. -/
theorem floor_tendsto (hr : Tendsto r atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun j => ((⌊c * r j⌋₊ : ℕ) : ℝ) / r j) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc).comp (tendsto_natCast_atTop_atTop.comp hr)

theorem floor_succ_tendsto (hr : Tendsto r atTop atTop) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun j => ((-((⌊c * r j⌋₊ : ℕ) : ℤ) - 1 : ℤ) : ℝ) / r j) atTop (𝓝 (-c)) := by
  have h₁ : Tendsto (fun j => (1 : ℝ) / (r j : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hr).const_div_atTop 1
  have h₂ := (floor_tendsto hr hc).neg.sub h₁
  rw [sub_zero] at h₂
  refine h₂.congr fun j => ?_
  push_cast
  ring

/-- For large indices the box has all required properties. -/
theorem box_ready (he : Extremal ν a b η r h A) (hp : 0 < p 0) (h₀ : 2 * p 0 ≤ H)
    (h₁ : 2 * |p 1| ≤ H) (h₂ : 2 * |p 2| ≤ H) (N : ℕ) :
    ∀ᶠ j in atTop, 0 < r j ∧ 1 ≤ H * r j ∧ 2 ≤ ⌊H * r j⌋₊ ∧
      angle ⌊H * r j⌋₊ ⌊2 ^ N * H * r j⌋₊ (cell (mesh (r j)) p) = 1 ∧
      angle ⌊H * r j⌋₊ ⌊2 ^ N * H * r j⌋₊ (M (cell (mesh (r j)) p)) = 0 ∧
      DependsOn (far ν a b (r j) (h j))
        {u | angle ⌊H * r j⌋₊ ⌊2 ^ N * H * r j⌋₊ u = 0} := by
  have hH : 0 < H := by linarith
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  have hr' : Tendsto (fun j => (r j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  filter_upwards [hr.eventually_gt_atTop 0, hr'.eventually_ge_atTop (4 / H),
    hr'.eventually_ge_atTop (1 / p 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 ^ N * H + 6)] with j k₀ k₁ k₂ k₃
  have hj' : (0 : ℝ) < r j := by exact_mod_cast k₀
  have k₄ : 4 ≤ H * r j := by rwa [div_le_iff₀' hH] at k₁
  have k₅ : 1 ≤ p 0 * r j := by rwa [div_le_iff₀' hp] at k₂
  have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  have hNH : H * r j ≤ 2 ^ N * H * r j := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h2
  obtain ⟨e₁, e₂⟩ := angle_cell (L := ⌊H * r j⌋₊) (l := ⌊2 ^ N * H * r j⌋₊) k₀ h₀ h₁ h₂ k₅ k₄
    (Nat.lt_floor_add_one _) (hNH.trans_lt (Nat.lt_floor_add_one _))
  refine ⟨k₀, by linarith, Nat.le_floor (by push_cast; linarith), e₁, e₂, far_off ν a b ?_⟩
  have k₆ : ((⌊2 ^ N * H * r j⌋₊ : ℕ) : ℝ) ≤ 2 ^ N * H * r j := Nat.floor_le (by positivity)
  have k₇ : ((j * r j : ℕ) : ℝ) ≤ h j := by exact_mod_cast he.distant j
  have k₈ : (2 ^ N * H + 6) * r j < j * r j := mul_lt_mul_of_pos_right k₃ hj'
  have : ((⌊2 ^ N * H * r j⌋₊ + 6 * r j : ℕ) : ℝ) < ((2 * h j : ℕ) : ℝ) := by
    push_cast at k₇ ⊢
    linarith [(Nat.cast_nonneg (h j) : (0 : ℝ) ≤ h j)]
  exact_mod_cast this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
