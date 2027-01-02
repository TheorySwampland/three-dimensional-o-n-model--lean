module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose all magnetic and free-cube constants before choosing the arm. Even at the far end the exponential screening error is bounded by the same power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open Recovery.Layer.Band.Tree (combine width_combine)
open QFTInfra.Foundation (Point radius)
open Layout (point mesh)
open Stress (position)
variable {v : Point 2}

open TreeJet.Elevation (height price)
variable {ψ : RealTest} {e : Tag.Gain} {ξ κ : ℝ}

structure Tariff (hν : IsFreeBoundaryState betaChi ν) (ψ : RealTest) (e : Tag.Gain)
    (ξ κ : ℝ) (ρ : Spacing) where
  β : ℝ
  pos : 0 < β
  B : ℝ
  cap : 1 ≤ B
  L₀ : ℕ
  minimum : 1 ≤ L₀
  U : ℝ
  estimate : Estimates hν ψ e ξ κ (price ρ+1) β B L₀ U
  H : ℝ
  first : 1 ≤ H
  full : Cube.Cost ν H
  K : ℝ
  second : 0 < K
  free : TreeJet.Replace.Cost K

theorem tariff (hν : IsFreeBoundaryState betaChi ν)
    (hf : Magnet.Correct ν ψ e ξ κ) (ρ : Spacing) :
    Nonempty (Tariff hν ψ e ξ κ ρ) := by
  obtain ⟨β,hβ,B,hB,L₀,hL,U,he⟩ := estimates hν hf
    (show 0 < price ρ+1 by unfold price; positivity)
  obtain ⟨H,hH,hc⟩ := Cube.cost hν Current.bounded_twist
  obtain ⟨K,hK,hk⟩ := TreeJet.Replace.cost
  exact ⟨β,hβ,B,hB,L₀,hL,U,he,H,hH,hc,K,hK,hk⟩

namespace Tariff

variable (a₀ : Tariff hν ψ e ξ κ ρ)

def total (C : ℝ) := a₀.H*a₀.B + (a₀.B+C + a₀.K*a₀.B)

theorem cover (hc : 1 ≤ C) : a₀.B ≤ a₀.total C := by
  have hb := a₀.cap
  unfold total
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity) a₀.first)
    (add_nonneg (by positivity) (mul_nonneg a₀.second.le (by positivity)))

def Late (m j : ℕ) (τ : Spacing) :=
  a₀.U ≤ j ∧ 2 ≤ √(j:ℝ) ∧ start m ρ τ ≤ √(j:ℝ) ∧
    (TreeJet.Layout.budget m 1:ℝ)*a₀.β ≤ j

theorem late (m : ℕ) (τ : Spacing) : ∀ᶠ j : ℕ in atTop, a₀.Late m j τ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := Real.tendsto_sqrt_atTop.comp ht
  exact (ht.eventually_ge_atTop _).and ((he.eventually_ge_atTop _).and
    ((he.eventually_ge_atTop _).and (ht.eventually_ge_atTop _)))

variable {a₀}

theorem Late.at_zone (ha : a₀.Late m j τ) (h : Layout.Zone m N j p R ρ τ r) :
    a₀.U ≤ r.val ∧ 2 ≤ √r.val ∧ start m ρ τ ≤ √r.val ∧
      exp (-((j:ℝ)^2)) ≤ r.val^(-a₀.β) := by
  have hj : (j:ℝ) ≤ r.val := by
    have ht : (j:ℝ) ≤ (j:ℝ)^(4*N) :=
      le_self_pow₀ (Nat.one_le_cast.mpr h.positive) (by have := h.exponent; omega)
    have hw : (1:ℝ) ≤ 128 * width m :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (width_pos _))
    exact ((ht.trans (le_mul_of_one_le_left (by positivity) hw)).trans h.lower).trans
      (h.thin.trans (mul_le_of_le_one_left r.property.le h.unit_le))
  refine ⟨ha.1.trans hj,ha.2.1.trans (sqrt_le_sqrt hj),ha.2.2.1.trans (sqrt_le_sqrt hj),?_⟩
  have hu : r.val ≤ exp ((TreeJet.Layout.budget m 1:ℝ)*j) :=
    (show r.val ≤ Layout.size m j by linarith only [h.upper,norm_nonneg p,r.property]).trans
      (Layout.size_bound le_rfl)
  rw [Real.rpow_def_of_pos r.property,exp_le_exp,mul_neg,neg_le_neg_iff,sq]
  exact (mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp r.property).mpr hu)
    a₀.pos.le).trans ((mul_right_comm ..).le.trans
      (mul_le_mul_of_nonneg_right ha.2.2.2 (Nat.cast_nonneg _)))

end Tariff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
