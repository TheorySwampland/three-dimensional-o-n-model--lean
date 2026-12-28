module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Growth

/-!
# Exact equivalence of the physical and limiting degree bounds

The transfer exponent is chosen above both the target and an
available initial degree. At each target scale a much smaller
fixed initial scale absorbs the latter. This also applies to real
linear combinations chosen after extraction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {B q v : ℝ}

theorem floor_upper (hu : 0 < u) {m : ℕ} (hm : 0 < m) :
    (mesh m).val * ⌊u * m⌋₊ ≤ u := by
  rw [mesh_val hm, inv_mul_le_iff₀ (Nat.cast_pos.mpr hm), mul_comm (m : ℝ)]
  exact Nat.floor_le (by positivity)

theorem small_initial (hn : Tendsto n atTop atTop) (hu : 0 < u)
    (hB : 0 < B) (hd : V.Degree b) (hq : b < q) (p : ℝ) :
    ∃ v : ℝ, 0 < v ∧ 2*v < u ∧ ∀ᶠ j in atTop,
      ((mesh (n j)).val * ⌊v * n j⌋₊) ^ q * prediction (V.X j) ⌊v * n j⌋₊ ≤
        B * ((mesh (n j)).val * ⌊u * n j⌋₊) ^ (q-p) := by
  obtain ⟨A, hA, hh⟩ := hd
  have hl : Tendsto (fun v : ℝ => A * v ^ (q-b)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 _ (Or.inr (sub_pos.mpr hq).le)).tendsto.const_mul A
    simp only [Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨v, ⟨hv, hsmall⟩, h₁, h₂⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos hu))).and
      (hh.and (hl.eventually_lt_const (mul_pos hB (Real.rpow_pos_of_pos hu (q-p)))))).exists
  refine ⟨v, hv, by linarith, ?_⟩
  have h₃ : v ^ q * (A * v ^ (-b)) < B * u ^ (q-p) := by
    rw [mul_left_comm, ← Real.rpow_add hv, ← sub_eq_add_neg]
    exact h₂
  have ha := ((PointSource.fraction_limit hn hv).rpow_const (p := q)
    (Or.inl hv.ne')).mul_const (A * v ^ (-b))
  have hb := ((PointSource.fraction_limit hn hu).rpow_const (p := q-p)
    (Or.inl hu.ne')).const_mul B
  filter_upwards [h₁, ha.eventually_lt hb h₃] with j h₄ h₅
  exact (mul_le_mul_of_nonneg_left h₄ (Real.rpow_nonneg
    (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _)).trans h₅.le

theorem degree_of_mirrors (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (ht : Current.BoundedTwist) (hd : V.Degree b)
    (hB : 0 < B) (hm : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ v : ℝ, 0 < v →
      ∀ᶠ j in atTop, ∀ k : ℕ, (mesh (n j)).val * k ∈ Set.Icc v u →
        mirror ν (V.X j) k ≤ B * ((mesh (n j)).val * k) ^ (-p)) : V.Degree p := by
  let q := max 0 (max p b) + 1
  have hq : 0 ≤ q := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hp : p ≤ q := (le_max_left _ b).trans
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hb : b < q := ((le_max_right p _).trans (le_max_right 0 _)).trans_lt (lt_add_one _)
  obtain ⟨C, hC, ht'⟩ := exists_transfer hν ht hq
  let D := C * (B+B)
  refine ⟨D + 1, by unfold D; positivity, ?_⟩
  filter_upwards [hm, self_mem_nhdsWithin] with u hm' hu'
  have hu : 0 < u := hu'
  obtain ⟨v, hv, hvu, hi⟩ := small_initial hn hu hB hd hb p
  have hR := (PointSource.fraction_limit hn hv).const_mul 2
  have hU := PointSource.fraction_limit hn hu
  have hD := (hU.rpow_const (p := -p) (Or.inl hu.ne')).const_mul D
  have hg := fraction_grows hn hv
  filter_upwards [hg.eventually ht', hg.eventually_gt_atTop 0, V.support_fraction hv,
    hn.eventually_gt_atTop 0, hR.eventually_lt hU hvu, hR.eventually_const_le (by linarith : v < 2*v),
    hD.eventually_le_const (mul_lt_mul_of_pos_right (lt_add_one D) (Real.rpow_pos_of_pos hu (-p))),
    hi, hm' v hv] with j htr hr hs hj h₁ h₂ h₃ h₄ h₅
  have hmul : (mesh (n j)).val * ((2 * ⌊v * n j⌋₊ : ℕ) : ℝ) =
      2 * ((mesh (n j)).val * ⌊v * n j⌋₊) := by rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
  have hL : 2 * ⌊v * n j⌋₊ ≤ ⌊u * n j⌋₊ := by
    exact Nat.cast_le.mp ((mul_le_mul_iff_right₀ (mesh (n j)).property).mp
      (hmul.trans_le h₁.le))
  refine (htr.bound hC hB hp hr hL (V.bounded j)
    (dependsOn_box_mono hs (V.support j)) h₄ ?_).trans h₃
  intro k hk hk'
  exact h₅ k ⟨(h₂.trans_eq hmul.symm).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hk) (mesh (n j)).property.le), (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk') (mesh (n j)).property.le).trans (floor_upper hu hj)⟩

theorem System.degree_iff (P : System ν z n E) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (x : E) (p : ℝ) :
    x ∈ P.space p ↔ ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), P.plane t x x ≤ C * t ^ (-2*p) := by
  refine ⟨fun hx => (P.model p).growth P.free ht hn ⟨x, hx⟩, fun hx => ?_⟩
  obtain ⟨B, hB, h⟩ := P.compact_of_growth hn hx
  obtain ⟨b, hd⟩ := P.degree x
  exact degree_of_mirrors P.free hn ht hd hB h

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
