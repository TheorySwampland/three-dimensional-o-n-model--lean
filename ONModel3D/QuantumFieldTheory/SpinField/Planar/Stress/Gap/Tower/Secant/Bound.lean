module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update

/-!
# A finite physical secant and its mirror estimate

Every edge of the lattice path is paid for at a common inner mirror.
Its gain cancels the number of steps after physical normalization.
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

namespace Secant

open Construction.Displacement (step step_mem InBox inBox_bounded rate rate_pos)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_shift shift_sub)

variable {r k : ℕ} {B R v : ℝ}

def diff (a₀ : Spacing) (i : Fin 3) (r : ℕ) (X : Observable) : Observable :=
  (a₀.val * r)⁻¹ • incr (r • step i) X

theorem step_box (i : Fin 3) (r : ℕ) : r • step i ∈ box r := by
  induction r with
  | zero => rw [zero_smul]; exact Displacement.origin_mem 0
  | succ r ih =>
    rw [succ_nsmul]
    exact Displacement.add_mem ih (step_mem i)

theorem scalar (hX : IsScalarProbe X) (a₀ : Spacing) (i : Fin 3) (r : ℕ) :
    IsScalarProbe (diff a₀ i r X) := by
  have h := (Infinity.shift_scalar (r • step i) hX).combination hX
    (a₀.val * r)⁻¹ (-(a₀.val * r)⁻¹)
  simpa only [diff, incr, smul_add, smul_neg, neg_smul, sub_eq_add_neg] using h

theorem support (hx : DependsOn X (box r : Set Site)) (a₀ : Spacing) (i : Fin 3) :
    DependsOn (diff a₀ i r X) (box (8*r) : Set Site) := by
  intro σ τ h
  have h₁ := dependsOn_box_mono (by omega : r ≤ 8*r) hx h
  have h₂ : shift (r • step i) X σ = shift (r • step i) X τ := by
    apply hx
    exact fun x hm => h _ (Critical.Cut.box_subset (by omega : r+r ≤ 8*r)
      (Displacement.add_mem (step_box i r) hm))
  simp only [diff, incr, Pi.smul_apply, Pi.sub_apply, h₁, h₂]

theorem mirror_diff (hν : IsFreeBoundaryState betaChi ν)
    (hX : InBox ν r X) (hr : 0 < r) (hs : 16*r ≤ s) (a₀ : Spacing) (i : Fin 3) :
    mirror ν (diff a₀ i r X) s ≤
      3 * rate / (a₀.val * s) * mirror ν X (s/2) := by
  have hp : 0 < s := by omega
  have hF (v : Site) (hv : v ∈ box r) : InBox ν s (shift v X) :=
    (hX.move hν hv).enlarge (by omega)
  have he (v : Site) (hv : v ∈ box r) (j : Fin 3) (_ : v + step j ∈ box r) :
      mirror ν (shift (v + step j) X - shift v X) s ≤ rate / s * mirror ν X (s/2) := by
    rw [← shift_shift, ← shift_sub]
    refine (Displacement.shift_le hν (hX.difference hν j) (by omega : r+1 ≤ s-r)
      (by omega : s-r+r ≤ s) hv).trans ?_
    exact Displacement.gradient_with_margin hν hX (by omega) (by omega) (by omega) hp j
  have h := Displacement.path_le hν hF
    (mul_nonneg (div_nonneg rate_pos.le (Nat.cast_nonneg _)) (mirror_nonneg ..)) he (step_box i r)
  rw [shift_zero] at h
  have ha : 0 < a₀.val := a₀.property
  rw [diff, Shell.mirror_smul, abs_of_pos (inv_pos.mpr (mul_pos ha (Nat.cast_pos.mpr hr)))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a₀.val * r)⁻¹)).trans_eq ?_
  field_simp

theorem mirror_power (hν : IsFreeBoundaryState betaChi ν)
    (hX : InBox ν r X) (hr : 0 < r) (hs : 16*r ≤ s) (a₀ : Spacing) (i : Fin 3)
    (hm : mirror ν X (s/2) ≤ B * (a₀.val * s) ^ (-p)) :
    mirror ν (diff a₀ i r X) s ≤ 3 * rate * B * (a₀.val * s) ^ (-(p+1)) := by
  have ha : 0 < a₀.val * s := mul_pos a₀.property (Nat.cast_pos.mpr (by omega))
  refine (mirror_diff hν hX hr hs a₀ i).trans
    ((mul_le_mul_of_nonneg_left hm (div_nonneg (mul_nonneg (by norm_num) rate_pos.le)
      ha.le)).trans_eq ?_)
  rw [neg_add, Real.rpow_add ha, Real.rpow_neg_one]
  ring

/-- Compactness is applied to the physical height before the cost
at one fixed smaller scale is invoked. -/
theorem compact_mirror (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hd : V.Degree p) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ v : ℝ, 0 < v → ∀ᶠ j in atTop,
      ∀ k : ℕ, (mesh (n j)).val * k ∈ Set.Icc v R →
        mirror ν (V.X j) (k/2) ≤ B * ((mesh (n j)).val * k) ^ (-p) := by
  obtain ⟨C, hC, hc⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨A, R, hA, hR, ha⟩ := hd.power
  let B := C * A * (32 : ℝ) ^ p + 1
  refine ⟨B, R, by unfold B; positivity, hR, fun v hv => ?_⟩
  by_contra! hf
  choose f k hf hk hb using fun i : ℕ => show ∃ j k : ℕ, i < j ∧
      (mesh (n j)).val * k ∈ Set.Icc v R ∧
      B * ((mesh (n j)).val * k) ^ (-p) < mirror ν (V.X j) (k/2) from by
    obtain ⟨j, ⟨k, hk, hb⟩, hj⟩ := (hf.and_eventually (eventually_gt_atTop i)).exists
    exact ⟨j, k, hj, hk, hb⟩
  have hg : Tendsto f atTop atTop := tendsto_atTop_mono (fun i => (hf i).le) tendsto_id
  obtain ⟨t, ht, φ, hφ, hh⟩ := isCompact_Icc.tendsto_subseq hk
  have ht' := hv.trans_le ht.1
  have hφ' := hg.comp hφ.tendsto_atTop
  have hw : 0 < t/32 := by positivity
  have hh' : C * (A * (t/32)^(-p)) < B * t^(-p) := by
    rw [Real.div_rpow ht'.le (by norm_num : (0:ℝ) ≤ 32),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 32), div_inv_eq_mul]
    unfold B
    have := Real.rpow_pos_of_pos ht' (-p)
    linarith
  have hl := ((hh.rpow_const (p := -p) (Or.inl ht'.ne')).const_mul B).eventually_const_lt hh'
  have hr := (((PointSource.fraction_limit hn hw).comp hφ').const_mul 24).eventually_lt hh
    (by linarith)
  obtain ⟨i, hi, hi', hs, hr', hp⟩ := (hl.and (hr.and (hφ'.eventually
    ((V.support_fraction hw).and (((fraction_grows hn hw).eventually_gt_atTop 0).and
      (ha _ hw (by linarith [ht.2]))))))).exists
  have hle : 24 * ⌊t/32 * n (f (φ i))⌋₊ < k (φ i) := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (mul_lt_mul_iff_right₀ (mesh (n (f (φ i)))).property).mp
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
    exact hi'
  have hhx := inBox_bounded ν (V.bounded _) (dependsOn_box_mono hs (V.support _))
  refine (hb (φ i)).not_ge ((hc _ hr' _ hhx.measurable hhx.memLp hhx.dependsOn _ ?_).trans
    ((mul_le_mul_of_nonneg_left hp hC.le).trans hi.le))
  change 8 * ⌊t/32 * n (f (φ i))⌋₊ < k (φ i)/2
  change 0 < ⌊t/32 * n (f (φ i))⌋₊ at hr'
  omega

end Secant

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
