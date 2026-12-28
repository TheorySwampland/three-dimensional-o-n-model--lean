module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-!
# The limit of the spin-one square

The normalized square of the antisymmetric pair is logarithmically
convex in the width, bounded, and independent of the direction. It
decreases to its infimum as the width tends to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open Stress.Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Stress.Shear (endpoints endpoints_good endpoints_smooth endpoints_fixed Direction)
open Stress.Shear.Angle (Regular Isotropic e radius_e pair_e)
open scoped Topology ContDiff RealInnerProductSpace
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {P : Four} {Δ r : ℝ}
    {n : Point 2}

def squareScale (Δ : ℝ) : ℝ := ((2 : ℝ) ^ (2 * Δ - 2) / 2) ^ 2

theorem squareScale_pos (Δ : ℝ) : 0 < squareScale Δ := by
  unfold squareScale
  positivity

private theorem prefactor (hr : 0 < r) :
    ((2 * r) ^ (2 * Δ - 2) / 2 * r ^ (-2 * Δ)) ^ 2 = squareScale Δ / r ^ 4 := by
  have he : r ^ (2 * Δ - 2) * r ^ (-2 * Δ) = (r ^ 2)⁻¹ := by
    rw [← Real.rpow_add hr, show 2 * Δ - 2 + -2 * Δ = -((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [Real.mul_rpow zero_le_two hr.le,
    show (2 : ℝ) ^ (2 * Δ - 2) * r ^ (2 * Δ - 2) / 2 * r ^ (-2 * Δ) =
      (2 : ℝ) ^ (2 * Δ - 2) / 2 * (r ^ (2 * Δ - 2) * r ^ (-2 * Δ)) by ring, he, squareScale]
  ring

/-- The four-spin reading is the norm of the antisymmetric shell. -/
theorem square_eq (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hr : 0 < r) (hr' : r < 1) (hn : radius n = 1) :
    spinOneSquare P Δ n r = squareScale Δ * (‖shell G Δ r n‖ ^ 2 / r ^ 4) := by
  have hd := Shear.shell_distinct hr hr' ⟨n, hn⟩ ⟨n, hn⟩
  have ha (a b c d : Fin 2) : Fin.append ![a, b] ![c, d] = ![a, b, c, d] := by
    funext k
    fin_cases k <;> rfl
  have hs (l : Fin 4 → Fin 2) : Radial.spin G 4 l ![r⁻¹ • n, -(r⁻¹ • n), r • n, -(r • n)] =
      P l ![r⁻¹ • n, -(r⁻¹ • n), r • n, -(r • n)] := hm l _ hd
  rw [← real_inner_self_eq_norm_sq, shell_inner hc hr hr' hr hr' hr (sq r) hn hn]
  simp only [oddPair, hs, Fin.sum_univ_two, labels, sign, cons_val_zero, cons_val_one]
  erw [ha, ha, ha, ha]
  simp only [spinOneSquare]
  rw [prefactor hr]
  ring

theorem square_nonneg (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hn : radius n = 1) (r : ℝ) (hr : 0 < r) (hr' : r < 1) : 0 ≤ spinOneSquare P Δ n r := by
  rw [square_eq hc hm hr hr' hn]
  exact mul_nonneg (squareScale_pos Δ).le (by positivity)

theorem square_direction (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hr : 0 < r) (hr' : r < 1) {u : Point 2} (hn : radius n = 1) (hu : radius u = 1) :
    spinOneSquare P Δ n r = spinOneSquare P Δ u r := by
  rw [square_eq hc hm hr hr' hn, square_eq hc hm hr hr' hu, shell_norm hc hr hr' hn hu]

/-- Cauchy–Schwarz at two widths bounds the square at their geometric mean. -/
theorem square_convex (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hn : radius n = 1) : Shear.GeometricConvex (spinOneSquare P Δ n) := by
  intro x hx hx' y hy hy' z hz he
  have hz' : z < 1 := by nlinarith [mul_lt_mul_of_pos_right hx' hy]
  have hs : ‖shell G Δ z n‖ ^ 2 ≤ ‖shell G Δ x n‖ * ‖shell G Δ y n‖ := by
    rw [← real_inner_self_eq_norm_sq, shell_inner hc hz hz' hz hz' hz (sq z) hn hn,
      ← shell_inner hc hx hx' hy hy' hz he hn hn]
    exact real_inner_le_norm _ _
  have hp : z ^ 4 = x ^ 2 * y ^ 2 := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, he, mul_pow]
  rw [square_eq hc hm hz hz' hn, square_eq hc hm hx hx' hn, square_eq hc hm hy hy' hn, hp]
  have hq := pow_le_pow_left₀ (sq_nonneg _) hs 2
  rw [show squareScale Δ * (‖shell G Δ x n‖ ^ 2 / x ^ 4) *
      (squareScale Δ * (‖shell G Δ y n‖ ^ 2 / y ^ 4)) =
      squareScale Δ ^ 2 * ((‖shell G Δ x n‖ * ‖shell G Δ y n‖) ^ 2 / (x ^ 2 * y ^ 2) ^ 2) by
    field_simp, mul_pow, div_pow]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (by positivity)) (sq_nonneg _)

theorem square_subpower (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hn : radius n = 1) : Shear.Subpower (spinOneSquare P Δ n) := by
  obtain ⟨B, hb⟩ := shell_bound hΔ hc
  apply Shear.Subpower.of_bound (C := squareScale Δ * B)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht ht'
  have h0 : 0 < t := ht
  have h1 : t < 1 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (square_nonneg hc hm hn t h0 h1),
    square_eq hc hm h0 h1 hn]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (hb t h0 ht'.le n hn))
    (squareScale_pos Δ).le

/-- The infimum of the spin-one square over all widths inside the ball. -/
def spinOneValue (P : Four) (Δ : ℝ) : ℝ :=
  sInf (spinOneSquare P Δ (e 0) '' Set.Ioo 0 1)

theorem spinOne_of_conformal (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x) : HasSpinOne P Δ (spinOneValue P Δ) := by
  intro n hn
  have h := (square_convex hc hm (radius_e 0)).limit (square_nonneg hc hm (radius_e 0))
    (square_subpower hΔ hc hm (radius_e 0))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)] with t ht ht'
  exact square_direction hc hm ht ht' (radius_e 0) hn

theorem spinOneValue_nonneg (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x) : 0 ≤ spinOneValue P Δ := by
  apply Real.sInf_nonneg
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  exact square_nonneg hc hm (radius_e 0) t ht ht'

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

/-- The spin-one coefficient exists for the conformal scaling limit and
is the same in every spatial direction. -/
theorem hasSpinOne (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    HasSpinOne (K 4) Δ (spinOneValue (K 4) Δ) :=
  spinOne_of_conformal h.lower (magneticExtension_conformal hν hS h)
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
