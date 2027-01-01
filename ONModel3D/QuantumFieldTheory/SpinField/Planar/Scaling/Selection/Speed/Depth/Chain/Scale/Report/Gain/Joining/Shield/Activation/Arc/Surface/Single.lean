module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! Read the same unpriced graph on overlapping registrations. Both widths and the model factors are retained in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

theorem Reads.single (h : Reads a R t k V) (z : Atlas.Space) (hz : ‖z‖ = 1)
    (w : Flow.Family)
    (hw : M.Valid Atlas.Cell.center (1/(n:ℝ)) (univ : Finset (Atlas.Cell n))
      (Graph.single z hz w)) (Y : Label I Z) :
    ∀ᶠ s in 𝓝 t, price M (1/(n:ℝ)) a (Graph.single z hz w) *
      R s (Y,⟨Graph.single z hz w,hw⟩) =
      k (Graph.single z hz w) * V s Y (Graph.single z hz w) :=
  h.mono fun _ he => he (Y,⟨_,hw⟩)

variable {κ' : Type} {F' : Frame κ'} {M' : Model F'} {n' : ℕ} {a' : Wide}
    {R' : ℝ → Table.Map (State I Z M' n')}

theorem Reads.same (h : Reads a R t k V) (h' : Reads a' R' t k V)
    {w : State I Z M n} {w' : State I Z M' n'}
    (hw : w.1 = w'.1) (he : w.2.val = w'.2.val) :
    ∀ᶠ s in 𝓝 t, charge a w * R s w = charge a' w' * R' s w' := by
  filter_upwards [h,h'] with s hs hs'
  exact (hs w).trans (by rw [hw,he]; exact (hs' w').symm)

theorem Reads.change (h : Reads a R t k V) (h' : Reads a' R' t k V)
    {w : State I Z M n} {w' : State I Z M' n'}
    (hw : w.1 = w'.1) (he : w.2.val = w'.2.val) :
    ∀ᶠ s in 𝓝 t, R s w = (charge a' w' / charge a w) * R' s w' := by
  filter_upwards [h.same h' hw he] with s hs
  apply mul_left_cancel₀ (charge_pos a w).ne'
  rw [← mul_assoc,mul_div_cancel₀ _ (charge_pos a w).ne']
  exact hs

theorem Reads.coefficient (h : Reads a R t k V) (h' : Reads a' R' t k V)
    (hr : AnalyticAt ℝ R t) (hr' : AnalyticAt ℝ R' t)
    {w : State I Z M n} {w' : State I Z M' n'}
    (hw : w.1 = w'.1) (he : w.2.val = w'.2.val) (j : ℕ) :
    charge a w * coeff t R j w = charge a' w' * coeff t R' j w' := by
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  have h₁ := (expands hr).map (charge a w • Table.eval w)
  have h₂ := (expands hr').map (charge a' w' • Table.eval w')
  exact congrFun (h₁.unique h₂ (ht.eventually (h.same h' hw he))) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
