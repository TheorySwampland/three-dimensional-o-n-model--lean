module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Entry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Roll the lower column by a single relative period. The diagram row, the lower column, and the exterior reference each keep their own normalization. -/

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

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Rate F δ γ)

local notation "Inputs" => Both (X →L[ℝ] (ι → ℝ))
local notation "Outputs" => Both (X →L[ℝ] Table.Map Hulled)
local notation "W" => Table.Map (Address ι)

def route (ι : Type) [MeasurableSpace ι] (a : ℤ) :
    Table.Map (Address ι) →L[ℝ] Sheets Hulled ι :=
  Flow.pullback (fun p => (a,p)) (measurable_const.prodMk measurable_id)
    (fun p => strip c a p.2.1) ((measurable_strip c a).comp (measurable_fst.comp measurable_snd))
    (Real.exp_pos _).le fun p => strip_le c a p.2.1

omit [Fintype ι] in
theorem route_apply (a j : ℤ) (p : Hulled) (i : ι) (x : W) :
    route c ι a x (j,p,i) = strip c a p * x (a,j,p,i) := rfl

theorem route_norm (ι : Type) [MeasurableSpace ι] (a : ℤ) :
    ‖route c ι a‖ ≤ exp (δ/2 * log F.period) :=
  Flow.pullback_norm ..

def pulse (X ι : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [MeasurableSpace ι]
    (j a : ℤ) : Table.Map (Address ι) →L[ℝ] Both (X →L[ℝ] (ι → ℝ)) →L[ℝ]
      X →L[ℝ] Table.Map Hulled :=
  (Exterior.slot X c.ρ j a).comp
    ((entry Hulled ι (Time.discount F (δ/2)) j).comp (route c ι a))

theorem pulse_apply (j a : ℤ) (x : W) (z : Inputs) (y : X) (p : Hulled) :
    pulse c X ι j a x z y p =
      Exterior.weight c.ρ a * (Exterior.weight c.ρ (a+j))⁻¹ *
        ∑ i, branch (a+j) z y i * (Time.discount F (δ/2)^j.natAbs *
          (strip c a p * x (a,j,p,i))) := by
  change Exterior.weight c.ρ a * (Exterior.weight c.ρ (a+j))⁻¹ *
    (entry Hulled ι (Time.discount F (δ/2)) j (route c ι a x) (branch (a+j) z y) p) = _
  simp only [entry_apply,route_apply]

def amount (F : Frame κ) (δ : ℝ) (ι : Type) [Fintype ι] :=
  (Fintype.card ι : ℝ) * exp (δ/2 * log F.period)

theorem amount_nonneg (F : Frame κ) (δ : ℝ) (ι : Type) [Fintype ι] : 0 ≤ amount F δ ι :=
  mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem pulse_bound (j a : ℤ) (x : W) (z : Inputs) :
    ‖pulse c X ι j a x z‖ ≤
      amount F δ ι * (Time.discount F (δ/2)/c.ρ)^j.natAbs * ‖x‖ * ‖z‖ := by
  have ht := (Term.half c.margin).unit.1
  have hr := c.interval.1
  let L := entry Hulled ι (Time.discount F (δ/2)) j
  have hL := entry_bound Hulled ι ht.le j
  have hu := route_norm c ι a
  have h₁ : ‖L (route c ι a x)‖ ≤
      (Fintype.card ι * Time.discount F (δ/2)^j.natAbs) * (exp (δ/2 * log F.period) * ‖x‖) :=
    (L.le_opNorm _).trans (mul_le_mul hL (((route c ι a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (norm_nonneg _) (by positivity))
  refine (Exterior.slot_bound (show c.ρ ∈ Set.Ioc (0:ℝ) 1 from ⟨hr,c.inner.2.le⟩)
    j a (L (route c ι a x)) z).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (inv_nonneg.mpr (Exterior.weight_pos hr j).le)) (norm_nonneg _)).trans_eq ?_
  rw [amount,Exterior.weight,div_pow,div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
