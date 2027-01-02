module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay each expanded shell directly at its signed clock, without periodizing the original centered observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {mark : Fin 2 → A → ℝ} {s : ℕ} {x y : X}

open Meet (window depth PositiveScale)
open Reconcile.Endpoint (inner_length)
variable {l : Filter ℕ} {w : ℕ → ℝ} {ε : ℝ} {C r n₀ : ℕ}
local notation "v₀" => Letter.Period.Magnetic.Recovery.Local.Grid.unit
local notation "a₀" => Signal.step F j

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem integrate (hf : Flow.Fit F) (hs : Range F j g) (hj : 1 ≤ j) (hn : n ≤ j)
    (h : Room F m C r n₀ j) (he : 0 < ε)
    (hp : Template.Bounded m C j r n₀ (Reconcile.Endpoint.length F) k mark U (V s j) s
      (ceiling F N) (ε/2) (error F N k))
    (hcost : v₀ * F.ratio.val^3 * 64 * 2 ≤ exp (ε/2*j))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (i : Fin F.ends.count) {k' : ℕ} (hk : k' ≤ k) :
    let f := column F mark U V s j x y g i k'
    IntegrableOn f (shell F N g n) ∧
      (∫ z in shell F N g n, |f z|) ≤ exp (ε*j-rate F k*n) := by
  intro f
  refine ⟨integrable hf hs.one,(integral (D := 2*exp (ε/2*j-rate F k*n)) (by positivity) hf hs.one hk ?_).trans
    (pay hcost (rate F k*n))⟩
  intro c hb
  refine hb.pay hf hs hj hn (half_pos he).le ?_
  have hstart : (width m:ℝ)^(j/2) ≤ ‖c‖ := by
    rw [← h.width_eq]
    exact hs.low.trans (hb.start hf)
  obtain ⟨_,hl,hl'⟩ := h.sizes hs
  exact hp x y hx hy (diameter a₀ g) hl hl' (h.layout hs)
    (sites F a₀ g i) (F.ends.inner i).color (unit F a₀ g)
    ((Fintype.card_fin _).trans_le (inner_length F i)) (h.locations hs hf i)
    c hstart (hb.gate hf hs.one) (hb.limit hs hj hn)

set_option maxHeartbeats 2400000 in
theorem result (hw : PositiveScale l w) (hf : Flow.Fit F) (hm : F.period = (width m:ℝ))
    (h : ∀ k : ℕ, ∀ ε > (0:ℝ), ∃ r ≥ 3, ∃ n₀ : ℕ, ∃ C ≥ 1, ∀ D ≥ 1, ∀ᶠ s in l,
      let j := depth w D s
      Template.Bounded m C j r n₀ (Reconcile.Endpoint.length F) k mark U (V s j) s
        (ceiling F N) ε (error F N k)) :
    Bounded l w F N mark U V := by
  intro k
  refine ⟨rate F k,rate_pos hf k,?_⟩
  intro B
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*B)]
    with D hD hd ε he
  obtain ⟨r,hr,n₀,C,hC,hu⟩ := h k (ε/2) (half_pos he)
  have ht := Whitney.Read.depth_top hw hD
  filter_upwards [hu D hD,span hw hd,ht.eventually_ge_atTop 1,
    ht.eventually (room hm hC (show 1 ≤ r by omega) n₀),ht.eventually (reserve F he)]
    with s hp hsize hj hr hcost j x y hx hy t ht n hn i k' hk
  have hg := range_of_time F ((mul_le_mul_of_nonneg_left ht zero_le_two).trans hsize)
  exact integrate hf hg hj (depth_le hsize hn) hr he hp hcost hx hy i hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
