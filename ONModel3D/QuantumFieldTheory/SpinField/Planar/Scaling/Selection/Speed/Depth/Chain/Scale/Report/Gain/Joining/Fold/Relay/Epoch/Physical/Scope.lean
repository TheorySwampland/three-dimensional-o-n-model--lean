module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Context

/-! The covered cylinder contains every stopping radius. Its first
polynomial lower bound remains valid at each of the stopping levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical

open Critical Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Relay.Layout (Context)

variable {κ A : Type} [Fintype A] {m N j B n L d : ℕ} {p : Site}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    {R ρ r : Spacing} {ε : ℝ}

theorem scope (h : Context K N j B n p R ρ F b ε r)
    (hj : 1 ≤ j) (hB : 1 < B) (hr : (j:ℝ)^d ≤ r.val)
    (hn : (B:ℝ)^n*r.val ≤ (width m:ℝ)^j) (hw : (width m:ℝ)^j ≤ R.val*width L) :
    1 ≤ r.val ∧ (B:ℝ)^n ≤ R.val*width L ∧
      (∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j) ∧
      ∀ i ≤ n, (j:ℝ)^d ≤ (Layout.level F.ratio r i).val := by
  have hr₀ : 1 ≤ r.val := (one_le_pow₀ (Nat.one_le_cast.mpr hj)).trans hr
  obtain ⟨hL,hu⟩ := initial hB.le hr₀ hn hw
  have hF : 1 ≤ F.ratio.val := h.plan.ratio.symm ▸ (Nat.one_le_cast.mpr hB.le : (1:ℝ) ≤ B)
  exact ⟨hr₀,hL,hu,fun i _ => hr.trans (le_mul_of_one_le_left r.property.le (one_le_pow₀ hF))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical
end
