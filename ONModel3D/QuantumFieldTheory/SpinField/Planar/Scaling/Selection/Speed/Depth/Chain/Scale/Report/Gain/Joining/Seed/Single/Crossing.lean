module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trailhead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Long
import Mathlib.Tactic.Linarith

/-! A fixed wide strip gives a uniform scalar report price for a
single release. Every list has a minimum length proportional
to the width of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

open MeasureTheory NonGaussian
open Raw.Exchange (splice Carries)
open Frontier (Ordered)
open scoped ENNReal
variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {e : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {Y : Type} {f : Draw L.region (L.State B U) → Y}
    {a x y : Draw L.region (L.State B U)}
    {θ : ℝ}
    (A : Scene.Arena g mask Z 0)

open Posterior (Priced)
open Shield.Lattice (Mesh Choice gain theta span folder course)
variable {k : ℕ} {α δ β : ℝ} [IsProbabilityMeasure μ.law]
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    {j : ℕ}

set_option maxHeartbeats 1200000 in
theorem crossing (c : Choice R (ranks s.length R) k α δ β)
    (g : Scene L ℓ 0 v R o σ) (mask : Issue L s.length → Prop)
    (hv : Visible g J F)
    (hc : History.Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (ht : Carries μ ξ K e.weight)
    (hb : Carries ν ξ K (fun _ => 1)) (he : ∀ u v, e.external u = e.external v)
    (hu : ∀ i ∈ e.terms, 0 < L.level i)
    (hw : 9*j ≤ 8*v) (hr : 512*span R (ranks s.length R) k ≤ v)
    (hf : Enclosed (outer (g.mesh mask).balls (fun _ => True) o v (span R (ranks s.length R) k))
      (j+2*span R (ranks s.length R) k) F f)
    (hm : ∀ I : Finset (Query L s.length ℓ 0 v R o), (I : Set _).Pairwise (g.mesh mask).apart →
      wideLength v (span R (ranks s.length R) k)+1 ≤ I.card →
      Zoom.Trail (g.mesh mask) (span R (ranks s.length R) k) I →
      Frontier.moment μ.law (Raw.hits (Spot.probes σ b s (spots g J mask) (fun _ => ν)) (theta R)) I ≤
        gain R δ ^ I.card) :
    Priced μ J F f (Projection.costAt (decay R (ranks s.length R) k) (coefficient α) v) := by
  let G := folder c g.positive g.raised mask
  let D := course G 1 1
  let M := g.mesh mask
  have ho : g.Order mask D := g.order_at c mask 1 1
  obtain ⟨n,hn⟩ := wide_band (L := D) M c.ranks (fun _ => True) o ho.split
    (fun i _ => g.small i.property.1) c.depth (u := (j:ℝ)) (by exact_mod_cast hw) hr
  have hp := zero_lt_one.trans_le c.big
  have hn' := Nat.cast_nonneg (α := ℝ) v
  have hreg := G.register 1 1 (Mesh.capacity R (ranks s.length R) (2*k))
    (m := k) (le_max_left _ _)
  have hheight : G.height 0 ≤ 2*v := by
    change capAt m ℓ 0 R 0 ≤ _
    rw [cap_zero]
    linarith only [hr,g.budget s.length k,Nat.cast_nonneg (α := ℝ) R]
  have hx := wide_horizon hn' hp c.long hheight
  refine Posterior.long (P := panel σ b s (spots g J mask))
    (V := Spot.probes σ b s (spots g J mask) (fun _ => ν)) (c.budget M) hn hn' hreg hx
    ?_
    (fun _ => screen (g.initial mask k (fun _ => True) (fun _ _ => trivial))
      ho hv hc hξ hk ht hb he hu hf)
    (Shield.path_cost c.big c.positive.le c.path le_rfl (wide_rate hn' hp).1)
  intro I hi hh hx'
  obtain ⟨u,hu,ht'⟩ := hx'
  refine hm I hi.split hh (Zoom.trailhead hp ?_ hu hh ht')
  exact fun i => (mul_le_of_le_one_right (Nat.cast_nonneg _) (g.small i.property.1)).trans c.wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
