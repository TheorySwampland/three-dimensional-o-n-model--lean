module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Scalar

/-! Control increments of a settled design at arbitrary positive wall heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le heightBound)
open Contact (innerRadius)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Set (FieldLaw 2)}
    {δ ρ H B : ℝ} {d : Design} {j : ℕ}

theorem wall_radius (a : Spacing) (hρ : 0 < ρ) (hu : ρ ≤ 1) (hs : a.val ≤ ρ/8) :
    1 ≤ innerRadius a ρ ∧ innerRadius a ρ ≤ innerRadius a 1 ∧
    ρ * innerRadius a 1 ≤ (2:ℝ) * innerRadius a ρ := by
  have ha : 0 < a.val := a.property
  have hden : 0 < 8 * a.val := mul_pos (by norm_num) ha
  have hr : 1 ≤ innerRadius a ρ := by
    apply Nat.le_floor
    rw [Nat.cast_one,one_le_div hden]
    linarith only [hs]
  refine ⟨hr,Nat.floor_mono (div_le_div_of_nonneg_right hu hden.le),?_⟩
  have hl : (innerRadius a 1 : ℝ) ≤ 1 / (8 * a.val) := Nat.floor_le (div_nonneg zero_le_one hden.le)
  have hb : ρ / (8 * a.val) < innerRadius a ρ + 1 := Nat.lt_floor_add_one _
  have hr' : (1:ℝ) ≤ innerRadius a ρ := Nat.one_le_cast.mpr hr
  refine (mul_le_mul_of_nonneg_left hl hρ.le).trans ?_
  rw [← mul_div_assoc,mul_one]
  linarith only [hb,hr']

private theorem ratio {L R r : ℕ} (hL : 1 ≤ L) (hR : L ≤ R) (hρ : 0 < ρ)
    (hr : ρ * (R:ℝ) ≤ 2 * L) : (r:ℝ) / L ≤ (2/ρ) * ((r:ℝ)/R) := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hL.trans hR)
  rw [div_mul_div_comm,div_le_div_iff₀ hl (by positivity)]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg r)).trans_eq (by ring)

theorem radius_margin (d : Design) (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (δ/4) ≤ ρ →
    ∀ {a : ℕ → Spacing}, Vanishing a → ∀ᶠ k in atTop,
      4 * d.extent (a k) j ≤ innerRadius (a k) ρ ∧ innerRadius (a k) ρ ≤ innerRadius (a k) 1 ∧
      ((d.extent (a k) j : ℝ) / innerRadius (a k) ρ) ^ (3+δ) ≤
        (2/ρ)^4 * fraction j ^ (3+δ/2) := by
  filter_upwards [d.smaller (by positivity : 0 < δ/8) (by linarith only [hd']),
    d.margin hd hd'] with j hj hm ρ hρ hu hj' a ha
  have hr : 0 < ρ/8 := by positivity
  filter_upwards [(d.relative_size ha j).eventually_le_const hj,ha.eventually_le_const hr,
    hm ha] with k hk he h₀
  let r := d.extent (a k) j
  let L := innerRadius (a k) ρ
  let R := innerRadius (a k) 1
  obtain ⟨hL,hR,hbig⟩ := wall_radius (a k) hρ hu he
  have hx := ratio (r := r) hL hR hρ hbig
  refine ⟨?_,hR,?_⟩
  · have ht : (r:ℝ)/R ≤ ρ/8 := by
      have ht' : fraction j ^ (1-δ/8) ≤ fraction j ^ (δ/4) :=
        Real.rpow_le_rpow_of_exponent_ge (fraction_pos _) (fraction_le _) (by linarith only [hd'])
      exact (hk.trans ht').trans (by linarith only [hj'])
    have hlt : (r:ℝ)/L ≤ 1/4 :=
      (hx.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by field_simp; ring)
    have hl := (div_le_iff₀ (Nat.cast_pos.mpr hL)).mp hlt
    exact_mod_cast (show (4:ℝ) * r ≤ L by linarith only [hl])
  refine (Real.rpow_le_rpow (by positivity) hx (by positivity : 0 ≤ 3+δ)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul ?_ h₀.2 (by positivity) (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hρ).mpr (by linarith only [hu]))
    (by push_cast; linarith only [hd'])

end

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le heightBound)
open Contact (innerRadius)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Set (FieldLaw 2)}
    {δ ρ H B : ℝ} {d : Design} {j : ℕ}

open Root.Gaussian.Design (choose_power place_bound)
open Root.Gaussian.Transfer (cut Wall)
open Stress.Fixed

def price (B δ ρ : ℝ) (j : ℕ) := (2/ρ)^4 * ((B+1) * fraction j ^ (δ/4))

theorem price_nonneg (hb : 1 ≤ B) (δ ρ : ℝ) (j : ℕ) : 0 ≤ price B δ ρ j := by
  have := fraction_pos j
  unfold price
  positivity

private theorem price_bound (hB : 1 ≤ B) (hρ : 0 < ρ) (hu : ρ ≤ 1)
    {x : ℝ} (hx : x ≤ (2/ρ)^4 * fraction j ^ (3+δ/2)) :
    heightBound δ j * (B*x) + fraction j ^ (δ/4) ≤ price B δ ρ j := by
  let c := (2/ρ)^4
  have hc : 1 ≤ c := one_le_pow₀ ((one_le_div hρ).mpr (by linarith only [hu]))
  have hb : 0 ≤ heightBound δ j := Real.rpow_nonneg (fraction_pos j).le _
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hB)) hb
  have h₂ := le_mul_of_one_le_left (Real.rpow_nonneg (fraction_pos j).le (δ/4)) hc
  have h₃ := place_bound (j := j) (δ := δ) hB le_rfl
  exact (add_le_add h₁ h₂).trans ((show
    heightBound δ j * (B * ((2/ρ)^4 * fraction j ^ (3+δ/2))) + c * fraction j ^ (δ/4) =
      c * (heightBound δ j * (B * fraction j ^ (3+δ/2)) + fraction j ^ (δ/4)) by
    unfold c; ring).le.trans (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hc)))

def WallSeries (d : Design) (S : LatticeFamily) (K : Set (FieldLaw 2)) (B δ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (δ/4) ≤ ρ →
    ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing), Realization S b a z Q →
    ∀ᶠ k in atTop, 4 * d.extent (a k) j ≤ innerRadius (a k) ρ ∧
      ∀ i t, lpNorm (Contact.project (b k) (box (innerRadius (a k) ρ))
        (d.column (b k) (a k) (j+1) i t - d.column (b k) (a k) j i t))
        2 (XY.freeState (b k)).toMeasure ≤ price B δ ρ j

theorem wall_series {U : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hU : 1 ≤ U)
    (hw : d.Walls S K δ U) : ∃ B : ℝ, 1 ≤ B ∧ WallSeries d S K B δ := by
  obtain ⟨B,hB,h⟩ := Root.Gaussian.Transfer.cutoff Current.bounded_twist hU hd hd'
  obtain ⟨p,hp,he⟩ := choose_power hd
  have hg := d.difference_moment (by omega : 1 ≤ 2*p) (by positivity : 0 < δ/8)
  refine ⟨B,hB,?_⟩
  filter_upwards [hw,radius_margin d hd hd',hg] with j hj hr hg' ρ hρ hu hsmall Q hQ b a z hx
  have hM : 0 < heightBound δ j := Real.rpow_pos_of_pos (fraction_pos _) _
  filter_upwards [hj Q hQ b a z hx,hr hρ hu hsmall hx.fine,hg' hx.fine]
    with k hk ⟨h₁,h₂,h₃⟩ hc
  refine ⟨h₁,fun i t => ?_⟩
  have hwall : Wall (b k) (cut (heightBound δ j)
      (d.column (b k) (a k) (j+1) i t - d.column (b k) (a k) j i t))
      (3+7*δ) U (d.extent (a k) j) (innerRadius (a k) ρ) :=
    fun hn hn' hx => hk i t hn (hn'.trans h₂) hx
  have h₄ := h (d.extent_one _ _) h₁
    ((d.column_continuous _ _ _ _ _).sub (d.column_continuous _ _ _ _ _))
    (d.pair_support _ _ _ _ _) hp hM (hc (b k) i t) hwall
  exact h₄.trans ((add_le_add le_rfl (he j)).trans (price_bound hB hρ hu h₃))

theorem settled_series (hs : d.Settled S K H 0 1) (hH : 0 ≤ H) :
    ∃ δ B : ℝ, 0 < δ ∧ δ < 1 ∧ 1 ≤ B ∧ WallSeries d S K B δ := by
  obtain ⟨U,q,γ,hU,hq,hγ,h⟩ := d.scalarBounds_of_undisplaced hs.undisplaced hH one_pos
  let δ := min (γ/7) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδγ : 7*δ ≤ γ := by
    have hh : δ ≤ γ/7 := min_le_left _ _
    linarith only [hh]
  obtain ⟨V,hV,hw⟩ := d.walls hd (by positivity) (d.centered_of_scalar hU hq hd hδγ h)
  obtain ⟨B,hB,hs⟩ := wall_series hd hd' hV hw
  exact ⟨δ,B,hd,hd',hB,hs⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series
end
