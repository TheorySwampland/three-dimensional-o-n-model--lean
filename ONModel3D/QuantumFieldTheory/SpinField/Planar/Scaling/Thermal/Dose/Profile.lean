module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Reflection positivity propagates an anchor through the entire heated
profile, independently of the behavior of the scaled mass. The positions
are rounded at the two initial lengths before forming the midpoint test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Critical Filter MeasureTheory NonGaussian
open Reheat (profile Anchor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {r s : ℝ}

theorem profile_midpoint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop)
    (hq : 0 ≤ q) (hr : 0 < r) (hs : 0 < s) :
    profile P (r+s) ^ 2 ≤ profile P r * profile P (r + 2*s) := by
  let x (i : ℕ) := ⌊r * (u i : ℝ)⌋₊
  let y (i : ℕ) := ⌊s * (u i : ℝ)⌋₊
  have hu := h.strict.tendsto_atTop
  have hu' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  have hx : Tendsto (fun i => (x i : ℝ) / u i) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp hu'
  have hy : Tendsto (fun i => (y i : ℝ) / u i) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs.le).comp hu'
  have h1 := Reheat.tendsto_axial hν hS hp h hT hq hr hx
  have h2 := Reheat.tendsto_axial hν hS hp h hT hq (add_pos hr hs)
    (y := fun i => x i + y i) ((hx.add hy).congr fun i => by rw [Nat.cast_add, add_div])
  have h3 := Reheat.tendsto_axial hν hS hp h hT hq (add_pos hr (mul_pos zero_lt_two hs))
    (y := fun i => x i + 2*y i) ((hx.add (hy.const_mul 2)).congr fun i => by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, add_div, mul_div_assoc])
  refine le_of_tendsto_of_tendsto (h2.pow 2) (h1.mul h3) ?_
  filter_upwards [Reheat.eventually_band hT hq hu] with i hi
  have hm := (free_regular (Length.in_band hi)).axial_logConvex (x i) (y i)
  rw [mul_pow,sq ((probeUnit ν S p _).val ^ 2),mul_mul_mul_comm _ _
    ((probeUnit ν S p _).val ^ 2)]
  exact mul_le_mul_of_nonneg_left hm (mul_self_nonneg _)

/-- Every finite positive separation has a strictly positive dot product.
Only one positive value and the two reflection planes are used. -/
theorem profile_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop)
    (hq : 0 ≤ q) (ha : Anchor ν S p T q u h.pos) (hs : 0 < s) :
    0 < profile P s := by
  obtain ⟨r,hr,c,hc,hl⟩ := ha
  have hanti := Reheat.profile_antitone hν hS hp h hT hq
  have hr' := hc.trans_le (ge_of_tendsto (Reheat.axis_limit hν hS hp h hT hq r hr) hl)
  have step (x : ℝ) (hx : 0 < x) (hpx : 0 < profile P x) :
      0 < profile P (3/2 * x) := by
    have hu := profile_midpoint hν hS hp h hT hq (half_pos hx) (half_pos hx)
    rw [add_halves, show x/2 + 2*(x/2) = 3/2*x by ring] at hu
    exact pos_of_mul_pos_right ((sq_pos_of_pos hpx).trans_le hu)
      (hpx.le.trans (hanti (half_pos hx) hx (half_lt_self hx).le))
  have hpow (n : ℕ) : 0 < profile P ((3/2)^n*r) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using hr'
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact step _ (by positivity) ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s/r) (by norm_num : (1:ℝ) < 3/2)
  exact (hpow n).trans_le (hanti hs (show 0 < (3/2)^n*r by positivity)
    ((div_lt_iff₀ hr).mp hn).le)

/-- A single heated realization at the largest dose controls the scaled
mass throughout the bounded dose interval. The bound can depend on q. -/
theorem rate_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop)
    (hq : 0 ≤ q) (ha : Anchor ν S p T q u h.pos) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi T m (u i) t < C := by
  have hp' {x : ℝ} (hx : 0 < x) := profile_positive hν hS hp h hT hq ha hx
  have h₁ := Reheat.axis_limit hν hS hp h hT hq 1 zero_lt_one
  have h₂ := Reheat.axis_limit hν hS hp h hT hq 2 zero_lt_two
  have he (n : ℕ) : ⌊(2:ℝ) * n⌋₊ = 2 * ⌊(1:ℝ) * n⌋₊ := by
    rw [one_mul,Nat.floor_natCast,← Nat.cast_two (R := ℝ),← Nat.cast_mul,Nat.floor_natCast]
  simp only [Reheat.value, Reheat.row, he] at h₁ h₂
  exact ⟨_,uniform_rate_upper_of_axial hT h.strict.tendsto_atTop hq zero_lt_one
    (hp' zero_lt_one) (hp' zero_lt_two) h₁ h₂ (lt_add_one _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
