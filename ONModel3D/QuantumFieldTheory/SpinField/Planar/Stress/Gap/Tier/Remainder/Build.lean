module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Raw

/-! # A first derivative bound on the compensated spin-two kernel

The half turn is a polynomial of degree four in a normalized linear
combination of three fixed generators. Its coefficients are uniformly
bounded on the sphere. An original two-point estimate of order seven
therefore loses only one power at the puncture after normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {x y : E}

private def size (z u : Space) : ℝ := (1 + ‖z‖ ^ (-(7:ℝ))) * ‖u‖

private def Bounded (R : Raw A U J H 4 3) (x : E) (Y : Space → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≠ 0, ∀ u : Space,
    |R.G z (R.L u x) (Y z)| ≤ C * size z u

variable {R : Raw A U J H 4 3} {Y Z : Space → E}

private theorem Bounded.add (hY : Bounded R x Y) (hZ : Bounded R x Z) :
    Bounded R x (fun z => Y z + Z z) := by
  obtain ⟨B,hB,hb⟩ := hY
  obtain ⟨C,hC,hc⟩ := hZ
  refine ⟨B+C, add_nonneg hB hC, fun z hz u => ?_⟩
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb _ hz _) (hc _ hz _))

private theorem Bounded.scale (hY : Bounded R x Y) (b : ℝ) :
    Bounded R x (fun z => b • Y z) := by
  obtain ⟨C,hC,hc⟩ := hY
  refine ⟨|b| * C, by positivity, fun z hz u => ?_⟩
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc z hz u) (abs_nonneg _)

private theorem Bounded.component (hY : Bounded R x Y) (i : Fin 3) :
    Bounded R x (fun z => normal z i • Y z) := by
  obtain ⟨C,hC,hc⟩ := hY
  refine ⟨C,hC,fun z hz u => ?_⟩
  have hi : |normal z i| ≤ 1 := by
    have he := abs_real_inner_le_norm (basis i) (normal z)
    rw [basis_unit,normal_length hz,basis,EuclideanSpace.inner_single_left,
      map_one,one_mul,one_mul] at he
    exact he
  rw [map_smul,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (hc _ hz _)

namespace Raw

variable (R : Raw A U J H 4 3)

private theorem bounded_power (hx : x ∈ sector A U 4 3) (n : ℕ)
    (hy : y ∈ sector A U 4 3) : Bounded R x (fun z => (axis A z ^ n) y) := by
  induction n generalizing y with
  | zero =>
    obtain ⟨C,hC,hc⟩ := R.rough rfl rfl _ hx _ hy
    refine ⟨C,hC,fun z hz u => ?_⟩
    simp only [pow_zero,one_apply_eq_self,size,← mul_assoc]
    exact hc _ hz _
  | succ n ih =>
    have hh (i : Fin 3) :=
      (ih (sector_axis R.orbit.law R.orbit.rotate i hy)).component i
    have he : (fun z => (axis A z ^ (n+1)) y) = (fun z =>
        (normal z 0 • ((axis A z ^ n) (A.T 0 y)) +
          normal z 1 • ((axis A z ^ n) (A.T 1 y))) +
          normal z 2 • ((axis A z ^ n) (A.T 2 y))) := by
      funext z
      rw [pow_succ,mul_apply_eq_comp]
      simp only [axis,along,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    rw [he]
    exact ((hh 0).add (hh 1)).add (hh 2)

private theorem bounded_turn (hx : x ∈ sector A U 4 3) (hy : y ∈ sector A U 4 3) :
    Bounded R x (fun z => rotation A 4 z y) := by
  have h₀ : Bounded R x (fun _ => y) := by simpa using R.bounded_power hx 0 hy
  exact (h₀.add ((R.bounded_power hx 2 hy).scale (8/3))).add
    ((R.bounded_power hx 4 hy).scale (2/3))

theorem regular (hx : x ∈ sector A U 4 3) (hy : y ∈ sector A U 4 3) :
    Regular 0 (fun z => remove R.G (rotation A 4) 4 3 z x y) := by
  obtain ⟨C,hC,hc⟩ := R.bounded_turn hx hy
  refine ⟨fun z hz => (R.analytic_remove hx.2 hy.2 hz).differentiableAt,
    C+1, by positivity, fun z hz => ?_⟩
  have hp := norm_pos_iff.mpr hz
  have he : ‖z‖^6 * ‖z‖ ^ (-(7:ℝ)) = ‖z‖ ^ (-2*(0:ℝ)-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]
    norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [R.first hx.2 hy.2 hz, remove_apply hz, Real.norm_eq_abs,abs_mul,
    show (2:ℝ)*3 = ↑(6:ℕ) by norm_num, Real.rpow_natCast]
  rw [show (-1:ℝ)^4 = 1 by norm_num, mul_one]
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖z‖^6)]
  refine (mul_le_mul_of_nonneg_left (hc z hz u) (by positivity : 0 ≤ ‖z‖^6)).trans ?_
  calc
    _ = C * (‖z‖^6 + ‖z‖ ^ (-2*(0:ℝ)-1)) * ‖u‖ := by
      rw [size, ← he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb : 0 ≤ ‖z‖ ^ (-2*(0:ℝ)-1) := by positivity
      nlinarith [show 0 ≤ ‖z‖^6 by positivity]

end Raw

namespace Raw

variable {m : ℕ} {d : ℝ} {N : Module.End ℝ E}

/-- Build the residual two-point system from the original pair, using
the upper level only to bound the short-distance heat squares. -/
def residual (R : Raw A U J H m d) (heat : A.Heat H N) (hd : d ≤ 3)
    (growth : ∀ x ∈ sector A U m d, ∃ C : ℝ,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), H r x x ≤ C * r ^ (-2*(3:ℝ))) :
    Residual A U J H m d where
  toRotations := R.orbit.turns
  G := R.G
  L := R.L
  orient := R.orient
  last := R.last
  oriented := R.oriented
  axis := R.plane
  squareAtOne := R.positive
  exchange := R.exchange
  reflect := R.reflect
  simultaneous _ ha _ hz _ hx _ hy := R.simultaneous ha hz hx hy
  stable := R.stable
  analytic _ hx _ hy _ hz := R.analytic_remove hx hy hz
  first _ hx _ hy _ hz := R.first hx hy hz
  second _ hx _ hy _ hz := R.second hx hy hz
  reflectL _ ha u _ hy := R.reflectL ha u hy
  ceiling := hd
  growth := growth
  heat := ⟨N,heat⟩
  regular hm he _ hx _ hy := by
    subst m d
    exact R.regular hx hy

end Raw
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
