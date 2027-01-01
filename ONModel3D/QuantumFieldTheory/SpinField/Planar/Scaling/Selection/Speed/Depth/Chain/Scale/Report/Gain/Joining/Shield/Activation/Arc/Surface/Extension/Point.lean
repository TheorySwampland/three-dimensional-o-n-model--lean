module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Election

/-! Use the actual registered graph, with all labels intact, as a coordinate of the analytic table. Its real-axis measurements come from the same physical sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

local notation "S" => Grade.Sample t b η C A Δ

open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)

local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η

open Spherical.Projection.Registration (Model)

local notation "M₀" => allowance b (bound F Δ * base t η) (matrixBound (D 0))

variable {m : Model F}

variable {I Z : Type} {n : ℕ} {a : Wide}

omit [Fintype κ] in
theorem price_le (ha : m.loss ≤ a.val) (g : Graph) (s : ℝ) :
    m.price s g ≤ Surface.price m s a g := by
  unfold Model.price Surface.price
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (size_nonneg F s g)))
    (mul_nonneg (pow_pos m.cost_pos _).le (pow_pos m.mark_pos _).le)

namespace Input

variable (e : Input t η Y D δ Δ r)

def fraction (b : Book κ) (a : Wide) (y : State I Z m n) : Curve r :=
  algebraMap ℝ _ (Surface.charge a y)⁻¹ * e.value b m y.2.val

theorem fraction_read (b : Book κ) (a : Wide) (y : State I Z m n) (x : ℝ) :
    read x (e.fraction b a y) = (Surface.charge a y)⁻¹ * read x (e.value b m y.2.val) := by
  rw [fraction,map_mul,AlgHom.commutes]
  rfl

theorem fraction_measurable (hf : Fit F) (p : S) (hp : Matches Y D δ x p)
    (hx : |x| < r) (m : Model F) (a : Wide) (I Z : Type) (n : ℕ) :
    Measurable (fun y : State I Z m n => read x (e.fraction b a y)) := by
  have h : Measurable (Mixed.Magnetic.globalAt p m) := by
    unfold Mixed.Magnetic.globalAt Grade.Sample.L
    exact Mixed.Borel.actual (X := Graph) (z := Graph.chosen m.guard F.ratio.val)
      (g := fun g => g) p.data.conformal b p.D F
      (Graph.measurable_chosen m.guard F.ratio.val) measurable_id
  simp only [fraction_read,e.read_value hf p hp hx]
  exact (charge_measurable a).inv.mul (h.comp (measurable_subtypeVal.comp measurable_snd))

theorem fraction_le (b : Book κ) (y : State I Z m n) {B : ℝ}
    (ha : m.loss ≤ a.val) (hb : 0 ≤ B)
    (h : ‖point z (e.value b m y.2.val)‖ ≤ B * m.price (1/(n:ℝ)) y.2.val) :
    ‖point z (e.fraction b a y)‖ ≤ B := by
  have hc := charge_pos a y
  have he (x : ℝ) : algebraMap ℝ ℂ x = (x:ℂ) := rfl
  rw [fraction,map_mul,AlgHom.commutes,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_comm _ B]
  exact h.trans (mul_le_mul_of_nonneg_left (price_le ha _ _) hb)

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
