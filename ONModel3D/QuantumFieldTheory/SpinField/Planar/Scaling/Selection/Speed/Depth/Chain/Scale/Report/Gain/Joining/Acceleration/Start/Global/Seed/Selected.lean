module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Begin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Piece

/-! At parameter zero a label selects exactly one homogeneous source. The single-cell and general physical products therefore agree after the terminal lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)
    (hw : 32^3*θ.val ≤ j.θ.val)
local notation "U" => low Q Δ p
local notation "σ" => 1/(n:ℝ)

open Coupling (mountedGraph)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable {I Z : Type} (r : Atlas.Resolution) (m : ℕ) (hₛ : s = (128*K)⁻¹)
    (S : Finset (Fin (r.count m))) (e : Patch.Mesh M K (r.width m))
    (b : Mark.Book κ) (D : Module.End ℝ (κ → ℝ)) (hf : Fit F)
local notation "J" => Fin (r.count m)
local notation "Y" => Cell (r.width m)
local notation "a₀" => Atlas.number (r.width m)
local notation "σ₀" => 1/((r.width m):ℝ)
local notation "L₀" => Grade.law (normalizedKernel Q) Δ
local notation "W" => Surface.State I Z M (r.width m)
local notation "G₀" => (fun i : ↥S => mountedGraph j g e (a₀ (Subtype.val i)))
local notation "r₀" => (fun _ (w : Local X.F u) => ((s/j.a.val)^Δ)^(Sigma.fst (Subtype.val w)))
open Pressure.Grid.Actual (label)
open Pressure.Convolution (Carried)
variable (x : Cell (r.width m) → low Q Δ p)
abbrev labels (r : Atlas.Resolution) (m : ℕ) :
    Finset (Fin (r.count m)) → Activation.Label (Cell (r.width m)) Unit :=
  label (r.width m)

local notation "y₀" => labels r m
local notation "S₀" => Surface.State (Cell (r.width m)) Unit M (r.width m)
local notation "part" => portion ht j g he hw r m
local notation "seed" => order ht j g he hw r m e
local notation "T₁" => (fun w : Surface.State (Cell (r.width m)) Unit M (r.width m) =>
  Finset.card (Activation.Label.seen (Prod.fst w)))

open Pressure.Convolution (lift)
open Pressure.Convolution.Raw.Surface (erase)
variable {L : Cell (r.width m) → Kernel (Cell (r.width m)) Unit M (r.width m)}
    {a : Wide} {B α : ℝ}
    (h : Bound a θ (Fintype.card (Cell (r.width m))) B (menu L))
    (u₀ : Rule a θ B L) (hd : Natural a θ (menu L))
    (ha : M.loss ≤ a.val)
    (hs : 0 < 1/((r.width m):ℝ)) (ρ : ℝ)
local notation "Λ" => lift M hs ρ
local notation "A₀" => Activation.Label.seen (y₀ S)
local notation "order₀" => seed x (y₀)
local notation "lifted₀" => (fun α A => portionAt ha h α A (order₀))
local notation "atom₀" => (fun i => Spherical.Projection.Carrier.total
  (Coupling.initial j g he e i Δ (x i)))

theorem initial_slice (l : ℕ) :
    slice (A₀) (h.reverse (order₀) 0 l) =
      if S.card = l then lower a θ (part S e x (y₀ S)) else 0 := by
  have hc : ∀ V : Finset J, (y₀ V).seen = (A₀) ↔ V = S :=
    fun V => ⟨fun he => image_injective (a₀).injective he,fun he => by rw [he]⟩
  rw [h.reverse_zero]
  unfold Seed.order
  rw [map_sum,map_sum]
  by_cases hh : S.card = l
  · rw [ite_eq_left hh,sum_eq_single_of_mem S (mem_powersetCard.mpr ⟨subset_univ _,hh⟩)]
    · rw [portion,load_slice,ite_eq_left rfl]
    intro V _ hv
    rw [portion,load_slice,ite_eq_right (mt (hc V).mp hv)]
  rw [ite_eq_right hh]
  refine sum_eq_zero fun V hv => ?_
  have hV : V ≠ S := by rintro rfl; exact hh (mem_powersetCard.mp hv).2
  rw [portion,load_slice,ite_eq_right (mt (hc V).mp hV)]

theorem initial_component :
    lifted₀ 0 (A₀) = erase M (r.width m) a ha (lower a θ (part S e x (y₀ S))) := by
  have hs₁ : HasSum (fun l => slice (A₀) (h.reverse (order₀) 0 l))
      (slice (A₀) (h.value (order₀) 0)) :=
    (h.polynomial_absolute (order₀) 0 (finite ht j g he hw r m e x (y₀))
      (by simp)).of_norm.hasSum.mapL _
  refine congrArg (erase M (r.width m) a ha) (hs₁.unique ?_)
  simpa only [initial_slice ht j g he hw r m S e x h] using
    hasSum_ite_eq' S.card (lower a θ (part S e x (y₀ S)))

include hₛ

theorem first_product :
    (Λ) (lifted₀ 0 (A₀)) = ∏ i : ↥S, (Λ) (atom₀ (a₀ i.val)) := by
  rw [initial_component]
  exact begin_product ht j g he hw ha h.room.le r m hₛ S e x (y₀ S) hs ρ

theorem first_single (i : Y) :
    (Λ) (lifted₀ 0 {i}) = (Λ) (atom₀ i) := by
  obtain ⟨l,rfl⟩ := (a₀).surjective i
  have he₁ : (y₀ {l}).seen = {a₀ l} := by
    exact Finset.image_singleton ..
  have hh := initial_component ht j g he hw r m {l} e x h ha
  dsimp only at hh
  rw [he₁] at hh
  exact (congrArg (Λ) hh).trans
    (begin_single ht j g he hw ha h.room.le r m hₛ e x (y₀ {l}) l hs ρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
