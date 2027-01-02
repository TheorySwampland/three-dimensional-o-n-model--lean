module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Atom

/-! It suffices to test the actual normalized ordinary words assembled at their own addresses on the two arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network Network.Flow
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Precision.Visit (vacant vacant_integral)
open Letter.Period.Magnetic.Initial (Separate)
open Letter.Period.Magnetic.Initial.Window (block emit fold fold_mul recursive OnPoints)
open Network.Flow.Slot (Mass)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q b : ℝ} {n k : ℕ}
    {θ : Wide} {Δ : ℝ} (c : Point 2) (r : Spacing)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {K : Interaction.Kernel 2}
    {M : Letter.Period.Magnetic.Placement.Layout F u b n}
    {H : Letter.Period.Magnetic.Placement.Layout F u b k}
local notation "Poly" => Letter.Period.Magnetic.Initial.Polynomial q
local notation "Sample" => Letter.Period.Magnetic.Initial.Sample
local notation "physical" => Mobius.Table.value K
local notation "shifted" => opposite c r Δ

open Letter.Period.Magnetic.Initial.Window (encoded encoded_stack placed_plain stack_plain encode_place)
open Precision.Visit (unit_shrink)

theorem assemble (g : Letter.Period.Magnetic.Initial.Layout F u q) (Δ : ℝ)
    (M : Letter.Period.Magnetic.Placement.Layout F u b n) {x : Fin n → Sample}
    (hx : ∀ i, Letter.Period.Magnetic.Initial.Good q (x i).2) :
    let w := M.assemble fun i => g.graph (x i)
    Plain w.val ∧ encoded Δ w.val = ∏ i, emit g Δ (M.scale i) (M.center i) (x i) := by
  refine ⟨stack_plain _ (fun i => placed_plain g (M.scale i) (M.center i) (hx i)),?_⟩
  have ht := encoded_stack Δ Frame.unit.2 (M.families fun i => g.graph (x i))
  rw [unit_shrink] at ht
  refine ht.trans (prod_congr rfl fun i _ => ?_)
  have hm : Frame.unit.2 * M.scale i = M.scale i := Subtype.ext (one_mul _)
  have hs : Frame.unit.2.val • M.center i = M.center i := one_smul ℝ _
  have he := encode_place g Δ Frame.unit.2 (M.scale i) (M.center i) (hx i)
  rw [hm,hs] at he
  exact he

theorem emit_pair {ψ : Mass F b →L[ℝ] Mass F b →L[ℝ] ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (he : ∀ (x : Fin n → Slot.Local F u) (y : Fin k → Slot.Local F u),
      Plain (M.assemble x).val → Plain (H.assemble y).val →
        ψ (Slot.point θ (M.assemble x)) (Slot.point θ (H.assemble y)) =
        physical (encoded Δ (M.assemble x).val * shifted (encoded Δ (H.assemble y).val))) :
    AtPoints c r g θ Δ K M H (fun x y => ψ (M.product θ hA hu x) (H.product θ hA hu y)) := by
  intro x y hx hy
  obtain ⟨ha,hx'⟩ := assemble g Δ M hx
  obtain ⟨hb,hy'⟩ := assemble g Δ H hy
  dsimp only
  rw [M.product_point,H.product_point,he _ _ ha hb,hx',hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
