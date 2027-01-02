module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Roll
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose both auxiliary exponential rates after fixing the desired outer clock. This leaves a strictly summable geometric charge for the relative clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100
variable {κ : Type} {F : Frame κ} {δ γ : ℝ}

structure Rate (F : Frame κ) (δ γ : ℝ) where
  margin : Margin F δ
  out : γ ∈ Set.Ioo (0:ℝ) 1
  ρ : ℝ
  inner : ρ ∈ Set.Ioo (Time.discount F (δ/2)) 1
  ε : ℝ
  room : ε ∈ Set.Ioc (0:ℝ) (δ/2)
  cost : γ ≤ exp (-ε)*ρ

theorem rates (h : Margin F δ) (hγ : γ ∈ Set.Ioo (0:ℝ) 1) : Nonempty (Rate F δ γ) := by
  obtain ⟨ρ,hm,hρ⟩ := exists_between (max_lt (Term.half h).unit.2 hγ.2)
  have h₀ := (le_max_left ..).trans_lt hm
  have h₁ := (le_max_right ..).trans_lt hm
  let ε := min (δ/2) (log (ρ/γ))
  have he : 0 < ε := lt_min (half_pos h.pos) (Real.log_pos ((one_lt_div hγ.1).mpr h₁))
  refine ⟨⟨h,hγ,ρ,⟨h₀,hρ⟩,ε,⟨he,min_le_left ..⟩,?_⟩⟩
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (le_div_iff₀ hγ.1).mp ((Real.le_log_iff_exp_le
    (div_pos (hγ.1.trans h₁) hγ.1)).mp (min_le_right ..))

variable (c : Rate F δ γ)

theorem Rate.interval : c.ρ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨(Term.half c.margin).unit.1.trans c.inner.1,c.inner.2⟩

theorem Rate.decay : Time.discount F (δ/2)/c.ρ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨div_pos (Term.half c.margin).unit.1 c.interval.1,(div_lt_one c.interval.1).mpr c.inner.1⟩

def strip (a : ℤ) (p : Hulled) :=
  (γ/(exp (-c.ε)*c.ρ))^a.natAbs * (Term.pay F δ p / exp (-(c.ε * Time.extent F p)))

theorem strip_le (a : ℤ) (p : Hulled) : |strip c a p| ≤ exp (δ/2 * log F.period) := by
  have hp := mul_pos (Real.exp_pos (-c.ε)) c.interval.1
  have hu := div_pos c.out.1 hp
  rw [strip,abs_mul,abs_of_pos (pow_pos hu _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ hu.le ((div_le_one hp).mpr c.cost))).trans (Term.pay_div c.margin c.room.2 p)

theorem measurable_strip (a : ℤ) : Measurable (strip c a) :=
  measurable_const.mul ((Term.measurable_pay F δ).div
    (measurable_const.mul (Time.measurable_extent F)).neg.exp)

theorem cancel {ι : Type} [MeasurableSpace ι] (D : Hulled → Prop)
    (a j : ℤ) (p : Hulled) (i : ι) :
    Exterior.weight c.ρ a * (Exterior.weight c.ρ (a+j))⁻¹ * strip c a p *
      (budget ι F D).fee c.ε (a,j,p,i) * c.ρ^(a+j).natAbs =
        γ^a.natAbs * Term.pay F δ p := by
  have h₀ := c.interval.1
  rw [Term.budget_fee,strip,Exterior.weight,Exterior.weight,div_pow,mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
