module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Block

/-! Feed the mixed moments directly to the magnetic joint law. Every polynomial is placed inside the region where the same old graph is measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Slot (Mass)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window
open Stress.Multiple.Expansion.Window (Block placeTest_support)
open Precision.Visit (vacant vacant_value vacant_compact vacant_integral)
open scoped Classical
variable {κ A : Type} [Fintype A] {F : Frame κ} {u q d : ℝ} {g : Layout F u q}
    {θ : Wide} {n : ℕ} {μ : FieldLaw 2} {O : Set (Point 2)} {Z : Field 2 → ℝ}
    {r : Fin n → Spacing} {z : Fin n → Point 2}
    {H : Mobius.Table → ℝ} {f : (Fin n → Mass F u) → ℝ}
    {Y : A → Mass F u} {T : Reader A}

theorem magnetic (hr : Reading μ O H Z) (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (hy : Represents g θ d Y T) (hm : FirstZero.RegularLaw μ)
    (hf : Separate f) (h : OnPoints g θ d r z vacant H f)
    (hO : ∀ i, ∀ y : Point 2, ‖y‖ ≤ q → (r i).val • y + z i ∈ O)
    {w : Fin n → Field 2 → Field 2} (hv : ∀ i, View μ d (r i) (z i) (w i))
    (a : Fin n → A) :
    f (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (w i ω)).mass (a i)) * Z ω ∂μ.toMeasure := by
  refine joint hw hy hm a (fun i => (hv i).preserves) hf hr.moments (fun p => ?_)
  let v := fun i => (Letter.Period.Magnetic.Initial.Window.block (p i)).place d (r i) (z i)
  have hc (i) : (v i).compact := (Letter.Period.Magnetic.Initial.Window.compact (p i)).place d (r i) (z i)
  have hs (i) : Supported O (v i) := block_support _ _ _ (hO i)
  obtain ⟨hi,he⟩ := hr.block (fused vacant v)
    (fused_compact vacant_compact hc) (fused_support hs)
  refine (recursive hw hf h hr.linear p).trans ((fold_eq vacant v _ hi).trans (he.trans ?_))
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [fused_value,vacant_value,mul_one]
  exact congrArg (· * Z ω) (prod_congr rfl fun i _ => (hv i).value (p i) ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
