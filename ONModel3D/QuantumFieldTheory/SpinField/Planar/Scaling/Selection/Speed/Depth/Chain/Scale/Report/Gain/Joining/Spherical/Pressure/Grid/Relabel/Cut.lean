module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Label

/-! Read a bounded table on labelled atoms at any fixed terminal price.
Truncation permits the weight ratio to grow with the graph size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

variable (A : Finset (Cell n)) (T : Table.Map (Surface.State (Cell n) Unit M n)) (b : Wide) (r : ℝ) (m : ℕ)

def cut (g : Graph) : ℝ :=
  if M.Valid Cell.center σ A g ∧ Surface.price M σ b g / M.price r g ≤ m then
    (Surface.price M σ b g / M.price r g) * T (pack M A g)
  else 0

theorem cut_measurable : Measurable (cut A T b r m) := by
  have hr := (Surface.price_measurable M σ b).div (M.measurable_price r)
  exact Measurable.ite
    ((M.measurable_valid Cell.center σ A).inter (measurableSet_le hr measurable_const))
    (hr.mul ((Table.measurable T).comp (pack_measurable M A))) measurable_const

theorem cut_bound (g : Graph) : ‖cut A T b r m g‖ ≤ m * ‖T‖ := by
  unfold cut
  split
  next h =>
    rw [norm_mul,Real.norm_of_nonneg (div_pos (Surface.price_pos ..) (M.price_pos ..)).le]
    exact mul_le_mul h.2 (Table.norm_eval_le _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

def probe : Table.Map Graph :=
  Table.ofBound _ (cut_measurable A T b r m) _ (cut_bound A T b r m)

theorem probe_read (g : Graph) :
    N.eval _ (M.raw r g) (probe A T b r m) =
      if M.Valid Cell.center σ A g ∧ Surface.price M σ b g / M.price r g ≤ m
      then Surface.price M σ b g * T (pack M A g) else 0 := by
  rw [Model.raw,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,probe,Table.ofBound_apply,cut]
  split
  · rw [← mul_assoc,mul_div_cancel₀ _ (M.price_pos r g).ne']
  rw [mul_zero]

variable {T} (h : Stable T)
include h in
theorem Stable.probe_symmetric : Symmetric M r (probe A T b r m) := by
  intro g f he
  rw [probe_read,probe_read,price he,original_price he]
  by_cases hg : M.Valid Cell.center σ A g
  · rw [h.packed A hg he]
    simp only [hg,valid he hg]
  have hf : ¬M.Valid Cell.center σ A f := fun hf => hg (valid he.symm hf)
  simp only [hg,hf,false_and,ite_false]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
