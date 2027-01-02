module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Charge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! After the block ratio and terminal table bound are chosen, take an
arbitrarily small common radius. The enlarged terminal count and regularity
constant are then independent of the number of refinements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
open Real (exp)
open Filter
variable {γ : ℝ}

open Reference

structure Budget (M : Model F) (b : ℕ) (ha : 0 ≤ A) (k : ℕ)
    (c D p δ γ L W R Z : ℝ) (d : ℕ) (C : ℝ) : Prop where
  charge : Charge M b ha k c D p δ γ L
  positive : 0 < C
  radius : 0 < R
  small : 5 * R ≤ 1
  volume : 1 ≤ (d:ℝ)*R
  near : W * (5*R) * exp 1 ≤ 1
  capacity : ∀ n > 0, Capacity n b A (D*(5*R)) ((1+D)*(5*R)) Z
    (multiple c D (allowance M b) p δ b)
  contact : Record.Acceptable A D R
  scalar : Cauchy.price R (3/2*(D*(5*R))) ≤ C
  packet : Cauchy.price R (2*(2*Z)) ≤ C
  terminal : Cauchy.price R (3/2*R) ≤ C

variable {d : ℕ} {W : ℝ}

theorem Budget.terms (h : Budget M b ha k c D p δ γ L W R Z d C)
    (w : Stage M E U n b ha c D (allowance M b)) : Terms w k p δ R Z 1 L C :=
  ⟨h.radius,h.charge.power,h.charge.grid n w.width w.positive,h.capacity n w.width,
    h.contact,h.scalar,h.packet,(le_max_right ..).trans h.charge.slope⟩

theorem Charge.budget (h : Charge M b ha k c D p δ γ L) (hW : 0 ≤ W) :
    ∃ s > (0:ℝ), ∃ Z ≥ (0:ℝ), ∀ R, 0 < R → R ≤ s →
      ∃ d : ℕ, ∀ᶠ C : ℝ in atTop, Budget M b ha k c D p δ γ L W R Z d C := by
  have hD := zero_le_one.trans h.minimum
  obtain ⟨ε,hε,hc⟩ := Geometry.available b A _ h.multiple_nonneg
  obtain ⟨t,ht,ha'⟩ := Record.available A D hD
  let Z := (b:ℝ)^3 * (multiple c D (allowance M b) p δ b * (ε+4*ε))
  have hZ := (hc 1 one_pos 0 0 hε.le hε.le).lower
  let q := (W+1)*5*exp 1
  have hq : 0 < q := by unfold q; positivity
  let s := min (min t (1/5)) (min (ε/((1+D)*5)) q⁻¹)
  have hs : 0 < s := lt_min (lt_min ht (by norm_num))
    (lt_min (by positivity) (inv_pos.mpr hq))
  refine ⟨s,hs,Z,hZ,?_⟩
  intro R hr hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp hu).1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp (le_min_iff.mp hu).2
  have hd : (1+D)*(5*R) ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at h₃
    exact (show (1+D)*(5*R) = R*((1+D)*5) by ring).le.trans h₃
  have hv : D*(5*R) ≤ ε := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity : 0 ≤ 5*R)).trans hd
  have hm : W*(5*R)*exp 1 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity : 0 ≤ 5*R)) (Real.exp_pos 1).le).trans ?_
    rw [show (W+1)*(5*R)*exp 1 = q*R by unfold q; ring]
    exact (mul_le_mul_of_nonneg_left h₄ hq.le).trans_eq (mul_inv_cancel₀ hq.ne')
  obtain ⟨d,hd'⟩ := exists_nat_gt (1/R)
  refine ⟨d,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (Cauchy.price R (3/2*(D*(5*R)))),
    eventually_ge_atTop (Cauchy.price R (2*(2*Z))),eventually_ge_atTop (Cauchy.price R (3/2*R))]
    with C hC hsc hpa hte
  exact ⟨h,hC,hr,by linarith only [h₂],(div_le_iff₀ hr).mp hd'.le,hm,
    fun n hn => hc n hn _ _ hv hd,ha' R hr h₁,hsc,hpa,hte⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
