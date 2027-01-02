module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Magnetic

/-! A mixed moment functional reading compact magnetic blocks in the actual region of the remaining unassigned letters. -/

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

def Supported (O : Set (Point 2)) (b : Block) := ∀ i, tsupport ⇑(b.f i) ⊆ O

structure Reading (μ : FieldLaw 2) (O : Set (Point 2)) (H : Mobius.Table → ℝ)
    (Z : Field 2 → ℝ) : Prop where
  linear : ∀ (a : ℝ) y, H (a • y) = H y * a
  measurable : Measurable Z
  moments : Moments μ Z
  block : ∀ b : Block, b.compact → Supported O b → Integrable (density b H) ∧
    integrate b H = ∫ ω, b.value ω * Z ω ∂μ.toMeasure

theorem fused_support {p : Fin n → Block} (h : ∀ i, Supported O (p i)) :
    Supported O (fused vacant p) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [fused]
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Block.join,Fin.append_left] using h 0 i
    | right i => simpa only [Block.join,Fin.append_right] using (ih (p := Fin.tail p) (fun j => h j.succ) i)

theorem block_support (p : Polynomial q) (a : Spacing) (x : Point 2)
    (he : ∀ y : Point 2, ‖y‖ ≤ q → a.val • y + x ∈ O) :
    Supported O ((Letter.Period.Magnetic.Initial.Window.block p).place d a x) := by
  intro i y hy
  obtain ⟨b,hb,rfl⟩ := placeTest_support d a x (Letter.Period.Magnetic.Initial.Window.compact p i) hy
  exact he b (mem_closedBall_zero_iff.mp (p.support (p.color i) hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
