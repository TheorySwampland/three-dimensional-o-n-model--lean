module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Gap

/-! The scale integral compares directly in the original Euclidean coordinates, even for charts containing marked legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}

variable (z : Atlas.Space) (hz : ‖z‖ = 1)

theorem count_image (ρ : Spacing) (w : Flow.Family) :
    count (image z hz ρ w).word.2 = count w.2 :=
  count_scale _ _

theorem Room.gap (h : Room M G u r X n ρ) (hn : 1/(n:ℝ) ≤ 1/8)
    (hs : 16*(1/(n:ℝ)) ≤ ρ.val) (w : Fiber G u r X) :
    (image z hz ρ w.val).gap (1/(n:ℝ)) ≤ 32^3 * gaps w.val.2 2 := by
  let p := fun i => (w.val.2 i).center
  let q := fun i => (w.val.2 i).first
  have he (i) : 1/8 ≤ Atlas.unit (ρ.val • p i + 0) := by
    have hh := unit_lower (h.bound w i)
    change 1/2 ≤ Atlas.unit ((Item.scale ρ (w.val.2 i)).center) at hh
    rw [Item.center_scale] at hh
    rw [add_zero]
    exact (by norm_num : (1:ℝ)/8 ≤ 1/2).trans hh
  have hp : (image z hz ρ w.val).point = Atlas.chart z ∘ fun i => ρ.val • p i + 0 := by
    funext i
    change Atlas.chart z ((Item.scale ρ (w.val.2 i)).center) = Atlas.chart z (ρ.val • p i + 0)
    rw [add_zero,Item.center_scale]
  have hq : (image z hz ρ w.val).initialScale =
      (fun i => Atlas.unit (ρ.val • p i + 0) * (ρ.val*q i)) := by
    funext i
    change Atlas.unit ((Item.scale ρ (w.val.2 i)).center) *
      (Item.scale ρ (w.val.2 i)).first = _
    rw [add_zero,Item.center_scale,Item.first_scale]
  rw [Graph.gap,hp,hq]
  exact Spherical.Projection.Footprint.scaled (p := p) (a := q) hz 0 he
    (fun i => (w.val.2 i).first_pos) (by positivity) hn ρ.property hs

structure Budget (M : Model F) (G : Frame κ) (n : ℕ) (ρ : Spacing)
    (a θ : Wide) (c : ℝ) : Prop where
  fine : 1/(n:ℝ) ≤ 1/8
  cells : 16*(1/(n:ℝ)) ≤ ρ.val
  width : 32^3*a.val ≤ θ.val
  cost : M.cost ≤ G.cost * exp (θ.val-a.val)
  mark : |c| * M.mark ≤ markPrice G.ratio.val * exp (θ.val-a.val)

theorem Budget.width_le (b : Budget M G n ρ a θ c) : a.val ≤ θ.val := by
  linarith only [b.width,a.nonneg]

theorem Room.size_le (h : Room M G u r X n ρ) (b : Budget M G n ρ a θ c)
    (w : Fiber G u r X) :
    (θ.val-a.val)*((w.val.1:ℝ)+count w.val.2) +
      a.val * Surface.size F (1/(n:ℝ)) (image z hz ρ w.val) ≤ θ.val * Slot.size G w.val := by
  have hh := h.gap z hz b.fine b.cells w
  have hg := mul_le_mul_of_nonneg_left hh (gapRate_pos F.ratio.val).le
  have hk := mul_le_mul_of_nonneg_left hg a.nonneg
  have hl := mul_le_mul_of_nonneg_right b.width
    (mul_nonneg (gapRate_pos F.ratio.val).le (Volume.nonneg (fun i => (w.val.2 i).center)
      (fun i => (w.val.2 i).first) 2))
  rw [Surface.size,Model.extent,count_image,Slot.size,h.ratio]
  change _ + a.val * (1+(w.val.1:ℝ)+count w.val.2+_) ≤ _
  change 32^3*a.val * (gapRate F.ratio.val * gaps w.val.2 2) ≤
    θ.val * (gapRate F.ratio.val * gaps w.val.2 2) at hl
  linarith only [hl,hk,b.width_le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
