module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! The continuous change of price preserves physical readings at every parameter and on every Taylor coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

namespace Background

open Spherical.Atlas
variable {α : Type} [Fintype α]
    (q : α → Atlas.Space) (d : α → ℝ) (hd : ∀ i, 0 < d i)
    (ha : a.val ≤ θ.val)
local notation "D" => 1/(m:ℝ)

def reprice : Table.Map W →L[ℝ] Table.Map W :=
  N.pull id (ratio q d a θ) measurable_id (measurable_ratio q d a θ)
    (Real.exp_pos _).le (ratio_bound q d hd ha)

theorem reprice_bound :
    ‖reprice (I := I) (Z := Z) (M := M) (m := m) q d hd ha‖ ≤
      exp (a.val * gapRate F.ratio.val * Gap.total q d D) :=
  N.norm_pull_le ..

theorem reprice_apply (T : Table.Map W) (w : W) :
    price M q d D θ w.2.val * reprice q d hd ha T w = Surface.charge a w * T w := by
  rw [reprice,N.pull_apply,id_eq,ratio,← mul_assoc,mul_div_cancel₀ _ (price_pos ..).ne']

theorem reprice_analytic {T : ℝ → Table.Map W} {t : ℝ} (ht : AnalyticAt ℝ T t) :
    AnalyticAt ℝ (reprice q d hd ha ∘ T) t :=
  ((reprice q d hd ha).analyticAt _).comp ht

theorem reprice_coeff {T : ℝ → Table.Map W} {t : ℝ} (ht : AnalyticAt ℝ T t)
    (j : ℕ) (w : W) :
    price M q d D θ w.2.val * coeff t (reprice q d hd ha ∘ T) j w =
      Surface.charge a w * coeff t T j w := by
  have he := (expands (reprice_analytic q d hd ha ht)).unique
    ((expands ht).map (reprice q d hd ha)) (.of_forall fun _ => rfl)
  rw [he]
  exact reprice_apply q d hd ha (coeff t T j) w

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
