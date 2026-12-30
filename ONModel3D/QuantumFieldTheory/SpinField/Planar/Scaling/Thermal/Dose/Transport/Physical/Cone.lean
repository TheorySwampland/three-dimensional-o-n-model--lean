module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
import Mathlib.Tactic.Linarith

/-! The nonnegative vectors in the limit space of the lattice planes. The cone is
defined by its pairings with nonnegative sections. It is self-dual and every
vector of it is represented by a nonnegative section. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
open Ultra (sections vector inner_vector norm_vector vector_surjective)
open Plane (Whole family)
open MeasureTheory Filter StatisticalMechanics
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

section Part

variable {g : ℂ → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ ‖z‖)

include hg hb in
private theorem part_memLp (y : Whole ν) : MemLp (fun z => (g (y.val z) : ℂ)) 2 ν.toMeasure := by
  refine (Lp.memLp y.val).of_le
    ((Complex.continuous_ofReal.comp hg).comp_aestronglyMeasurable (Lp.aestronglyMeasurable y.val))
    (.of_forall fun z => ?_)
  rw [Complex.norm_real]
  exact hb _

/-- A real continuous function of the values of a plane function. -/
private def part (y : Whole ν) : Whole ν :=
  ⟨(part_memLp hg hb y).toLp _, by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact ((Complex.continuous_ofReal.comp hg).comp_aestronglyMeasurable
      (mem_lpMeas_iff_aestronglyMeasurable.mp y.property)).congr (part_memLp hg hb y).coeFn_toLp.symm⟩

private theorem part_ae (y : Whole ν) : ⇑(part hg hb y).val =ᵐ[ν.toMeasure] fun z => (g (y.val z) : ℂ) :=
  (part_memLp hg hb y).coeFn_toLp

private theorem part_norm (y : Whole ν) : ‖part hg hb y‖ ≤ ‖y‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [part_ae hg hb y] with z hz
  change ‖(part hg hb y).val z‖ ≤ ‖y.val z‖
  rw [hz, Complex.norm_real]
  exact hb _

private theorem part_pair (y : Whole ν) : Integrable (fun z => g (y.val z) * y.val z : _ → ℂ) ν.toMeasure ∧
    ⟪part hg hb y, y⟫_ℂ = ∫ z, (g (y.val z) : ℂ) * y.val z ∂ν.toMeasure := by
  have he : (fun z => ⟪(part hg hb y).val z, y.val z⟫_ℂ) =ᵐ[ν.toMeasure] fun z => (g (y.val z) : ℂ) * y.val z := by
    filter_upwards [part_ae hg hb y] with z hz
    rw [hz, RCLike.inner_apply']
    simp
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) (part hg hb y).val y.val).congr he, by
    rw [Submodule.coe_inner, L2.inner_def]
    exact integral_congr_ae he⟩

private theorem part_square (y : Whole ν) : ‖part hg hb y‖ ^ 2 = ∫ z, g (y.val z) ^ 2 ∂ν.toMeasure := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (part hg hb y)
  rw [Submodule.coe_inner, L2.inner_def] at h
  have he : ∫ z, ⟪(part hg hb y).val z, (part hg hb y).val z⟫_ℂ ∂ν.toMeasure =
      ((∫ z, g (y.val z) ^ 2 ∂ν.toMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [part_ae hg hb y] with z hz
    rw [hz, RCLike.inner_apply']
    simp [sq]
  rw [he] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h.symm

private theorem part_re {c : ℝ} (h : ∀ z : ℂ, g z * z.re = c * g z ^ 2) (y : Whole ν) :
    (⟪part hg hb y, y⟫_ℂ).re = c * ‖part hg hb y‖ ^ 2 := by
  obtain ⟨hi, he⟩ := part_pair hg hb y
  rw [he, part_square, ← integral_const_mul]
  refine (integral_re hi).symm.trans (integral_congr_ae (.of_forall fun z => ?_))
  change ((g (y.val z) : ℂ) * y.val z).re = _
  rw [Complex.re_ofReal_mul, h]

private theorem part_im {c : ℝ} (h : ∀ z : ℂ, g z * z.im = c * g z ^ 2) (y : Whole ν) :
    (⟪part hg hb y, y⟫_ℂ).im = c * ‖part hg hb y‖ ^ 2 := by
  obtain ⟨hi, he⟩ := part_pair hg hb y
  rw [he, part_square, ← integral_const_mul]
  refine (integral_im hi).symm.trans (integral_congr_ae (.of_forall fun z => ?_))
  change ((g (y.val z) : ℂ) * y.val z).im = _
  rw [Complex.im_ofReal_mul, h]

private theorem part_positive (hp : ∀ z, 0 ≤ g z) (y : Whole ν) : (part hg hb y).val ∈ positive ν.toMeasure := by
  filter_upwards [part_ae hg hb y] with z hz
  rw [hz]
  exact ⟨hp _, rfl⟩

/-- A plane function with nonnegative pairings against nonnegative plane functions is nonnegative. -/
theorem whole_dual {y : Whole ν} (h : ∀ x : Whole ν, x.val ∈ positive ν.toMeasure →
    0 ≤ (⟪x, y⟫_ℂ).re ∧ (⟪x, y⟫_ℂ).im = 0) : y.val ∈ positive ν.toMeasure := by
  have key {g : ℂ → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ ‖z‖) (hz : ‖part hg hb y‖ ^ 2 = 0) :
      ∀ᵐ z ∂ν.toMeasure, g (y.val z) = 0 := by
    have h₀ : part hg hb y = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)
    filter_upwards [part_ae hg hb y, Lp.coeFn_zero ℂ 2 ν.toMeasure] with z h₁ h₂
    rw [h₀] at h₁
    exact Complex.ofReal_eq_zero.mp (h₁.symm.trans h₂)
  have m₂ (z : ℂ) : |max (-z.re) 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm z)) (norm_nonneg z)
  have c₂ : Continuous fun z : ℂ => max (-z.re) 0 := Complex.continuous_re.neg.max continuous_const
  have m₃ (z : ℂ) : |max z.im 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (norm_nonneg z)
  have m₄ (z : ℂ) : |max (-z.im) 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm z)) (norm_nonneg z)
  have c₃ : Continuous fun z : ℂ => max z.im 0 := Complex.continuous_im.max continuous_const
  have c₄ : Continuous fun z : ℂ => max (-z.im) 0 := Complex.continuous_im.neg.max continuous_const
  have h₂ := (h _ (part_positive c₂ m₂ (fun _ => le_max_right _ _) y)).1
  rw [part_re c₂ m₂ (c := -1) fun z => by rcases le_total 0 z.re with hz | hz <;> simp [hz, sq]] at h₂
  have h₃ := (h _ (part_positive c₃ m₃ (fun _ => le_max_right _ _) y)).2
  rw [part_im c₃ m₃ (c := 1) fun z => by rcases le_total 0 z.im with hz | hz <;> simp [hz, sq], one_mul] at h₃
  have h₄ := (h _ (part_positive c₄ m₄ (fun _ => le_max_right _ _) y)).2
  rw [part_im c₄ m₄ (c := -1) fun z => by rcases le_total 0 z.im with hz | hz <;> simp [hz, sq], neg_one_mul,
    neg_eq_zero] at h₄
  filter_upwards [key c₂ m₂ (le_antisymm (by linarith) (sq_nonneg _)), key c₃ m₃ h₃, key c₄ m₄ h₄] with z e₂ e₃ e₄
  exact ⟨neg_nonpos.mp (max_eq_right_iff.mp e₂), le_antisymm (max_eq_right_iff.mp e₃)
    (neg_nonpos.mp (max_eq_right_iff.mp e₄))⟩

end Part

/-- Every row of the section is a nonnegative function. -/
@[expose] def Upper (ξ : sections (family ν)) : Prop := ∀ i, (ξ.val i).val ∈ positive ν.toMeasure

variable (ν) in
/-- Nonnegative pairings with all nonnegative sections. -/
@[expose] def cone (U : Ultrafilter ℕ) : Set (Ultra.Space U (family ν)) :=
  {x | ∀ ξ : sections (family ν), Upper ξ → 0 ≤ (⟪vector U ξ, x⟫_ℂ).re ∧ (⟪vector U ξ, x⟫_ℂ).im = 0}

theorem cone_closed (U : Ultrafilter ℕ) : IsClosed (cone ν U) := by
  simp only [cone, Set.ofPred_forall]
  refine isClosed_iInter fun ξ => isClosed_iInter fun _ => ?_
  exact (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.inner continuous_id))).inter
    (isClosed_eq (Complex.continuous_im.comp (continuous_const.inner continuous_id)) continuous_const)

theorem Upper.pair {U : Ultrafilter ℕ} {ξ η : sections (family ν)} (hξ : Upper ξ) (hη : Upper η) :
    0 ≤ (⟪vector U ξ, vector U η⟫_ℂ).re ∧ (⟪vector U ξ, vector U η⟫_ℂ).im = 0 := by
  have hl := inner_vector U ξ η
  have hp (i : ℕ) := inner_positive (hξ i) (hη i)
  exact ⟨ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hl) fun i => (hp i).1,
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hl)
      (tendsto_const_nhds.congr fun i => ((hp i).2).symm)⟩

theorem Upper.mem {U : Ultrafilter ℕ} {ξ : sections (family ν)} (hξ : Upper ξ) : vector U ξ ∈ cone ν U :=
  fun _ hη => hη.pair hξ

/-- Every vector of the cone is represented by a nonnegative section. -/
theorem cone_section {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {x : Ultra.Space U (family ν)}
    (hx : x ∈ cone ν U) : ∃ ξ, Upper ξ ∧ vector U ξ = x := by
  obtain ⟨η, rfl⟩ := vector_surjective U (n := id) (tendsto_id.mono_left hu) x
  obtain ⟨C, hC⟩ := η.property
  have m₁ (z : ℂ) : |max z.re 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (Complex.abs_re_le_norm z)) (norm_nonneg z)
  have m₂ (z : ℂ) : |max (-z.re) 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm z)) (norm_nonneg z)
  have m₃ (z : ℂ) : |max z.im 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (norm_nonneg z)
  have m₄ (z : ℂ) : |max (-z.im) 0| ≤ ‖z‖ := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm z)) (norm_nonneg z)
  have c₁ : Continuous fun z : ℂ => max z.re 0 := Complex.continuous_re.max continuous_const
  have c₂ : Continuous fun z : ℂ => max (-z.re) 0 := Complex.continuous_re.neg.max continuous_const
  have c₃ : Continuous fun z : ℂ => max z.im 0 := Complex.continuous_im.max continuous_const
  have c₄ : Continuous fun z : ℂ => max (-z.im) 0 := Complex.continuous_im.neg.max continuous_const
  let b {g : ℂ → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ ‖z‖) : sections (family ν) :=
    ⟨fun i => part hg hb (η.val i), C, fun i => (part_norm hg hb _).trans (hC i)⟩
  have hn {g : ℂ → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ ‖z‖) :
      Tendsto (fun i => ‖part hg hb (η.val i)‖ ^ 2) U (𝓝 (‖vector U (b hg hb)‖ ^ 2)) :=
    (norm_vector U (b hg hb)).pow 2
  have hr {g : ℂ → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ ‖z‖) {c : ℝ}
      (h : ∀ z : ℂ, g z * z.re = c * g z ^ 2) :
      (⟪vector U (b hg hb), vector U η⟫_ℂ).re = c * ‖vector U (b hg hb)‖ ^ 2 :=
    tendsto_nhds_unique (((Complex.continuous_re.tendsto _).comp (inner_vector U (b hg hb) η)).congr
      fun i => part_re hg hb h (η.val i)) ((hn hg hb).const_mul c)
  have hi {g : ℂ → ℝ} (hg : Continuous g) (hb : ∀ z, |g z| ≤ ‖z‖) {c : ℝ}
      (h : ∀ z : ℂ, g z * z.im = c * g z ^ 2) :
      (⟪vector U (b hg hb), vector U η⟫_ℂ).im = c * ‖vector U (b hg hb)‖ ^ 2 :=
    tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp (inner_vector U (b hg hb) η)).congr
      fun i => part_im hg hb h (η.val i)) ((hn hg hb).const_mul c)
  have z₂ : vector U (b c₂ m₂) = 0 := by
    have h := (hx (b c₂ m₂) fun i => part_positive c₂ m₂ (fun _ => le_max_right _ _) _).1
    rw [hr c₂ m₂ (c := -1) fun z => by rcases le_total 0 z.re with hz | hz <;> simp [hz, sq]] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have z₃ : vector U (b c₃ m₃) = 0 := by
    have h := (hx (b c₃ m₃) fun i => part_positive c₃ m₃ (fun _ => le_max_right _ _) _).2
    rw [hi c₃ m₃ (c := 1) fun z => by rcases le_total 0 z.im with hz | hz <;> simp [hz, sq], one_mul] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  have z₄ : vector U (b c₄ m₄) = 0 := by
    have h := (hx (b c₄ m₄) fun i => part_positive c₄ m₄ (fun _ => le_max_right _ _) _).2
    rw [hi c₄ m₄ (c := -1) fun z => by rcases le_total 0 z.im with hz | hz <;> simp [hz, sq], neg_one_mul,
      neg_eq_zero] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  have hs : η + (b c₂ m₂ + Complex.I • b c₄ m₄) = b c₁ m₁ + Complex.I • b c₃ m₃ := by
    refine Subtype.ext (funext fun i => Subtype.ext (Lp.ext ?_))
    change ⇑((η.val i).val + ((part c₂ m₂ (η.val i)).val + Complex.I • (part c₄ m₄ (η.val i)).val))
      =ᵐ[ν.toMeasure] ⇑((part c₁ m₁ (η.val i)).val + Complex.I • (part c₃ m₃ (η.val i)).val)
    filter_upwards [part_ae c₁ m₁ (η.val i), part_ae c₂ m₂ (η.val i), part_ae c₃ m₃ (η.val i),
      part_ae c₄ m₄ (η.val i),
      Lp.coeFn_add (η.val i).val ((part c₂ m₂ (η.val i)).val + Complex.I • (part c₄ m₄ (η.val i)).val),
      Lp.coeFn_add (part c₂ m₂ (η.val i)).val (Complex.I • (part c₄ m₄ (η.val i)).val),
      Lp.coeFn_add (part c₁ m₁ (η.val i)).val (Complex.I • (part c₃ m₃ (η.val i)).val),
      Lp.coeFn_smul Complex.I (part c₃ m₃ (η.val i)).val,
      Lp.coeFn_smul Complex.I (part c₄ m₄ (η.val i)).val] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [h₅, h₇, Pi.add_apply, Pi.add_apply, h₆, Pi.add_apply, h₈, h₉, Pi.smul_apply, Pi.smul_apply, h₁, h₂, h₃, h₄,
      smul_eq_mul, smul_eq_mul]
    have hm (t : ℝ) : t + max (-t) 0 = max t 0 := by
      rcases le_total 0 t with ht | ht <;> simp [ht]
    refine Complex.ext ?_ ?_ <;> simp [hm]
  refine ⟨b c₁ m₁, fun i => part_positive c₁ m₁ (fun _ => le_max_right _ _) _, ?_⟩
  have h := congrArg (vector U) hs
  rw [map_add, map_add, map_add, map_smul, map_smul, z₂, z₃, z₄, smul_zero, add_zero, add_zero, add_zero] at h
  exact h.symm

/-- The cone is self-dual. -/
theorem cone_pair {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {x y : Ultra.Space U (family ν)}
    (hx : x ∈ cone ν U) (hy : y ∈ cone ν U) : 0 ≤ (⟪x, y⟫_ℂ).re ∧ (⟪x, y⟫_ℂ).im = 0 := by
  obtain ⟨ξ, hξ, rfl⟩ := cone_section hu hx
  exact hy ξ hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
