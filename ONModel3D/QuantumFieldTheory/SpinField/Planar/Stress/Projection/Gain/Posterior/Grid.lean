module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Twelfth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Budget

/-!
# Weighted arrays of translates

Normalize an array by the number of sites times the intended decay.
The estimate is uniform over all real coefficients bounded by one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Odd (width count cell reach)

variable {ι : Type} [Fintype ι] {c : ι → Site} {U V δ : ℝ} {d b R : ℕ}

def size (ι : Type) [Fintype ι] (p : ℝ) (r s : ℕ) :=
  (Fintype.card ι:ℝ)*((r:ℝ)/s)^p

theorem size_pos [Nonempty ι] (p : ℝ) (hr : 0 < r) (hs : 0 < s) : 0 < size ι p r s := by
  unfold size
  positivity

def reading (c : ι → Site) (X : Observable) (w : ι → ℝ) :=
  ∑ i, w i • shift (c i) X

def normalized (p : ℝ) (r s : ℕ) (c : ι → Site) (X : Observable) (w : ι → ℝ) :=
  (size ι p r s)⁻¹ • reading c X w

structure Grid (p U V : ℝ) (r s : ℕ) (c : ι → Site) (X : Observable) : Prop where
  radius : r ≤ s
  centers : ∀ i, c i ∈ box (s-r)
  square : ∀ w : ι → ℝ, (∀ i, |w i| ≤ 1) → normMoment s 2 (normalized p r s c X w) ≤ V
  twelfth : ∀ w : ι → ℝ, (∀ i, |w i| ≤ 1) → normMoment s 12 (normalized p r s c X w) ≤ U

theorem Grid.local (h : Grid p U V r s c X) (hX : Local r X) (w : ι → ℝ) :
    Local s (normalized p r s c X w) := by
  refine Local.smul (Local.sum fun i _ => Local.smul ?_ _) _
  exact ((hX.translate (h.centers i)).mono (by have := h.radius; omega))

theorem Source.square (h : Source p K r X) : normMoment r 2 X ≤ 1 + K^12 := by
  have h₁ := (integrable_const (μ := (freeCube r).toMeasure) (1:ℝ))
  have h₂ := h.toLocal.int_pow r 12
  have he (ω) : |X ω|^2 ≤ 1 + |X ω|^12 := by
    rcases le_total |X ω| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h (by decide : 2 ≤ 12)).trans (le_add_of_nonneg_left zero_le_one)
  refine (integral_mono (h.toLocal.int_pow _ _) (h₁.add h₂) he).trans ?_
  rw [integral_add' h₁ h₂, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl h.moment

theorem Grid.base (hX : Source p K r X) (hr : 0 < r) (hB : Budget d p C K U V δ) :
    Grid p U V r r (fun _ : Unit => 0) X := by
  have h (w : Unit → ℝ) (hw : ∀ i, |w i| ≤ 1) (k : ℕ) :
      normMoment r k (normalized p r r (fun _ : Unit => 0) X w) ≤ normMoment r k X := by
    have h₀ : size Unit p r r = 1 := by
      simp [size, div_self (Nat.cast_ne_zero.mpr hr.ne' : (r:ℝ) ≠ 0)]
    rw [normalized, h₀, inv_one, one_smul, reading, Fintype.sum_unique,
      QFTInfra.LatticeMaximalCorrelation.shift_zero, normMoment_smul]
    exact mul_le_of_le_one_left (normMoment_nonneg _ _ _) (pow_le_one₀ (abs_nonneg _) (hw _))
  exact ⟨le_rfl, fun _ => origin_mem _, fun w hw => (h w hw _).trans
    (hX.square.trans hB.base_two), fun w hw => (h w hw _).trans (hX.moment.trans hB.base_twelve)⟩

def grow (d s : ℕ) (c : ι → Site) (i : ↥(box d) × ι) := cell s i.1.val + c i.2

theorem size_grow (d : ℕ) (p : ℝ) (r s : ℕ) :
    size (↥(box d) × ι) p r (width d * s) = factor d p * size ι p r s := by
  have hd := width_pos d
  rw [size, size, factor, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, Nat.cast_mul,
    mul_comm (width d:ℝ), ← div_div, Real.div_rpow (by positivity) (by positivity), count]
  ring

theorem normalized_grow (d : ℕ) (p : ℝ) (r s : ℕ) (c : ι → Site) (X : Observable)
    (w : ↥(box d) × ι → ℝ) :
    normalized p r (width d * s) (grow d s c) X w =
      (factor d p)⁻¹ • total (fun i : ↥(box d) => cell s i.val)
        (fun i => normalized p r s c X (fun j => w (i,j))) := by
  funext ω
  rw [normalized, size_grow, mul_inv, ← smul_smul]
  simp only [total, normalized, reading, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, shift, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : QFTInfra.LatticeMaximalCorrelation.translate (grow d s c (i,j)) ω =
      QFTInfra.LatticeMaximalCorrelation.translate (c j)
        (QFTInfra.LatticeMaximalCorrelation.translate (cell s i.val) ω) := by
    funext u
    exact congrArg ω (add_assoc _ _ _)
  rw [he]

theorem Grid.grow_center (h : Grid p U V r s c X) (d : ℕ) (i : ↥(box d) × ι) :
    grow d s c i ∈ box (width d * s - r) := by
  have hs := h.radius
  have hd := Odd.radius_bound d s
  exact Cut.box_subset (show reach d s + (s-r) ≤ width d * s - r by omega)
    (add_mem (Odd.cell_inside s i.1.property) (h.centers i.2))

theorem Grid.separation (h : Grid p U V r s c X) (hs : 0 < s)
    {i j : ↥(box d)} (hij : i ≠ j) (u v : ι) :
    16*(s:ℝ) < dist (grow d s c (i,u)) (grow d s c (j,v)) := by
  have hd := Odd.cell_separated hs (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
  let a := cell s i.val
  let b := cell s j.val
  have hu : dist (grow d s c (i,u)) a ≤ s := by
    rw [grow, dist_eq_norm, show cell s (i,u).1.val = a from rfl, add_sub_cancel_left]
    exact mem_box_norm.mp (Cut.box_subset (Nat.sub_le s r) (h.centers u))
  have hv : dist (grow d s c (j,v)) b ≤ s := by
    rw [grow, dist_eq_norm, show cell s (j,v).1.val = b from rfl, add_sub_cancel_left]
    exact mem_box_norm.mp (Cut.box_subset (Nat.sub_le s r) (h.centers v))
  push_cast at hd
  rw [dist_comm _ a] at hu
  linarith only [hd, hu, hv, Nat.cast_nonneg (α := ℝ) s, dist_triangle a (grow d s c (i,u)) b,
    dist_triangle (grow d s c (i,u)) (grow d s c (j,v)) b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
