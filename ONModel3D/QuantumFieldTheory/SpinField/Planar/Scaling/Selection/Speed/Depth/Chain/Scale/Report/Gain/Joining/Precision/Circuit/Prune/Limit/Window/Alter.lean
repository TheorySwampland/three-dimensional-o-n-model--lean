module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Screen.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Window.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Window.Exterior

/-! An exterior-equivalent change of a field representative preserves every compact reading on a separated layout. -/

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

open Letter.Period.Magnetic
open Precision.Circuit.Prune
open Product (Screened)
open Precision.Visit (vacant)
open Initial.Window (fused block)
open Recovery.Strong.Magnetic (info)

variable {κ : Type} {F : Frame κ} {u v q : ℝ} {D : Set Item}
    {E : Mobius.Table} {Z U₀ U₁ H : Field 2 → ℝ}

def guardedRegion (F : Frame κ) (D : Set Item) : Set Volume.Space :=
  ⋃ i ∈ D, Metric.ball (Volume.center i.center) (F.protect * i.last F.ratio.val)

theorem block_exterior (hb : b.compact)
    (h : ∀ j, ∀ y ∈ tsupport ⇑(b.f j), ∀ a ∈ D,
      F.protect * a.last F.ratio.val ≤ radius (y-a.center)) :
    Measurable[info (Volume.center ⁻¹' (guardedRegion F D)ᶜ)] b.value := by
  refine block_local hb ?_
  intro j y hy hm
  obtain ⟨a,ha,hh⟩ := Set.mem_iUnion₂.mp hm
  rw [Metric.mem_ball,Volume.dist_center] at hh
  exact hh.not_ge (h j y hy a ha)

theorem alter_pair (hH : MemLp H 2 μ₀) (hZ : MemLp Z 2 μ₀)
    (h₀ : MemLp U₀ 2 μ₀) (h₁ : MemLp U₁ 2 μ₀) :
    (∫ ω, H ω * (Z + (U₁-U₀)) ω ∂μ₀) = (∫ ω, H ω * Z ω ∂μ₀) +
      ((∫ ω, H ω * U₁ ω ∂μ₀) - ∫ ω, H ω * U₀ ω ∂μ₀) := by
  have hi₁ : Integrable (fun ω => H ω * U₁ ω) μ₀ := hH.integrable_mul h₁
  have hi₀ : Integrable (fun ω => H ω * U₀ ω) μ₀ := hH.integrable_mul h₀
  have hi : Integrable (fun ω => H ω * U₁ ω - H ω * U₀ ω) μ₀ := hi₁.sub hi₀
  have hz : Integrable (fun ω => H ω * Z ω) μ₀ := hH.integrable_mul hZ
  simp only [Pi.add_apply,Pi.sub_apply,mul_add,mul_sub]
  rw [integral_add hz hi,integral_sub hi₁ hi₀]

theorem alter (s : Data μ K δ) (g : Initial.Layout F u q)
    (h : Optic.Fused F u v q D δ μ K E Z) (hZ : MemLp Z 2 μ₀)
    (ha : Screened μ (guardedRegion F D) U₀ U₁) :
    Optic.Fused F u v q D δ μ K E (Z + (U₁-U₀)) := by
  intro m L hl p
  have hh := h m L hl p
  obtain ⟨hb,hu⟩ := window_separated g hl δ p
  have hm := (block_powers s (fused Precision.Visit.vacant (fun i =>
    (Initial.Window.block (p i)).place δ (L.scale i) (L.center i)))).mem
  have h₁ := block_exterior hb hu
  have ht := alter_pair hm hZ ha.inside.1.mem ha.output.1.mem
  rw [ha.exterior h₁ hm,sub_self,add_zero] at ht
  simp only [Optic.vacant_product] at ht
  exact ⟨hh.1,hh.2.trans ht.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
