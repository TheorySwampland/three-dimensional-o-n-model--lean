module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Window.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Smooth

/-! A compact external block is a single test with every finite moment, even when its individual smooth supports overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network.Flow
open Network.Flow.Mark (Leg token)
open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_mono)
open Letter.Packet.Field.Annulus (band)
open Spherical (Hall Data)
open scoped Topology Classical RealInnerProductSpace

variable {μ : FieldLaw 2} {δ c ℓ R : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {ψ : RealTest}
    {n : ℕ} {w : Fin n → Leg} {a : Spacing} {p : Point 2}
    {f g : Leg → Prop} {X Y : Mark.Space ℝ} {U : Set (Point 2)}
local notation "μ₀" => μ.toMeasure
open Network
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window (density integrate)
open QFTInfra.Foundation (Config)

variable {b : Block}

local notation "E₀" => eval μ V δ ℓ c

open Letter.Packet.Field.Annulus (beyond)
open Spherical.Cell (spin spinRow local_record)

theorem block_powers (s : Data μ K δ) (b : Block) : Powers μ₀ b.value := by
  exact Powers.prod (U := fun i => spin (b.f i) (b.l i)) (S := univ)
    (fun i _ => spin_powers s _ _)

theorem block_local (hb : b.compact) (hu : ∀ j, tsupport ⇑(b.f j) ⊆ U) :
    Measurable[info U] b.value := by
  have hm (j : Fin b.n) : Measurable[info U] (spin (b.f j) (b.l j)) :=
    local_record (X := spinRow (b.f j) (b.l j)) (fun _ => hb j) (fun _ => hu j)
  let _ : MeasurableSpace (Field 2) := info U
  exact measurable_fun_prod univ fun j _ => hm j

theorem block_outside (hb : b.compact)
    (hu : ∀ i j, tsupport ⇑(b.f j) ⊆ beyond (w i).1 (width c (w i))) :
    Exterior c w b.value :=
  fun i => block_local hb (hu i)

theorem disjoint.injective_center (hw : disjoint c w) (hc : 0 < c) :
    Function.Injective (fun i => (w i).1) := by
  intro i j he
  by_contra hn
  have hp := (add_pos (width_pos hc (w i)) (width_pos hc (w j))).trans_le (hw.apart hc hn)
  change (w i).1 = (w j).1 at he
  rw [he,sub_self] at hp
  simp [Critical.Interaction.radius] at hp

theorem support_ne (hc : 0 < c) {v : Leg}
    (hu : U ⊆ beyond v.1 (width c v)) : v.1 ∉ U := by
  intro hv
  have h : 0 < radius (v.1-v.1) := (width_pos hc _).trans_le (hu hv)
  simp [radius] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
