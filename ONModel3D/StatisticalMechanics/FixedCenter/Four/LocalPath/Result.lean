module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath.Path
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Result

/-! The retained-sample likelihood comparison for the local spin or center lift. Only the incident branches enter the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Index)
open Leaf (Side corner)
open Five.Angular (Flow)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ θ : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))

theorem bound (h : Spot.Allow C δ) (hd : Fill.Degree G)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hsmall : b*C^8 ≤ 1/256)
    (j : Spot.Site V E) (x : World N V E m) (θ : ℝ) (neg : Bool)
    (hl : Spot.level G C j (Rotation.turn G θ x.1) ≤ Spot.size C)
    (hkeep : √(1-δ) * ‖Spot.value G j x.1 true‖ ≤
      ‖Spot.value G j (Spot.move G C δ θ neg j x.1) true‖)
    (hq : ∀ e ∈ Spot.localEdge G j, Fill.InBall C x.1.2 e)
    (hw : ∀ i : Index E, i.1.1.1 ∈ Spot.localEdge G j → Mesh.maximum x.2 i ≤ C * √b)
    (hn : ∀ i ∈ Spot.ends G j, (Arrow.total n i : ℝ) ≤ C^2) :
    Likelihood.mass G Δ t n x ≤ Keep.A * Likelihood.mass G Δ t n (Spot.revise G C δ θ neg j x) := by
  let y := Spot.revise G C δ θ neg j x
  have hq₀ (i : Side E) (hi : i ∈ Spot.ends G j) : Fill.InBall C x.1.2 i.1 :=
    hq i.1 (Spot.edge_of_mem G hi)
  have hq₁ (i : Side E) (hi : i ∈ Spot.ends G j) : Fill.InBall C y.1.2 i.1 :=
    move_ball G h θ neg j (q := x.1) (hq₀ i hi)
  have hw₀ (i : Side E) (hi : i ∈ Spot.ends G j) (l : Fin 2) :
      Mesh.maximum x.2 ((i,true),l) ≤ C * √b :=
    hw _ (Spot.edge_of_mem G hi)
  exact Keep.bound G t n x y (Spot.ends G j) (Spot.ends_card hd j)
    hΔ hm h.one hsmall h.pos h.half h.small
    (fun _ hi => amp_off G C δ θ neg x.1 hi)
    (fun _ hi => path_off G C δ θ Δ neg x hi)
    hn
    (fun i hi => Likelihood.amp_le G x.1 (center_le (q := x.1) h.one (hq₀ i hi) true))
    (fun i hi => Likelihood.amp_le G y.1 (center_le (q := y.1) h.one (hq₁ i hi) true))
    (fun i hi => amp_sub G h hl neg i (hq₀ i hi))
    (fun _ hi => amp_keep G hkeep hi)
    (fun i hi => safe G x i hΔ hm h.one hsmall (hq₀ i hi) (hw₀ i hi))
    (fun i hi => safe G y i hΔ hm h.one hsmall (hq₁ i hi) (hw₀ i hi))
    (fun i hi => path_sub G h x neg i hΔ hm hl (hq₀ i hi))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath
end
