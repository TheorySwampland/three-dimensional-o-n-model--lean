module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Swap

/-! Construct the true-angle screen on the weighted trial. The
probe prices use its unweighted law at every pixel, including
pixels already pinned in the standing record. -/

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

def Enclosed (Z : Zone (g.mesh mask).balls) (l : ℝ) (F : Evidence (L.State B U))
    (f : Draw L.region (L.State B U) → Y) :=
  ∀ x y, F.same x y → (∀ j : ↥L.region, dist Z.z (loc m ℓ 0 j.val) ≤ l →
    x.1 j = y.1 j) → f x = f y

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] [Nonempty B] [Nonempty U] in
theorem captured (hv : Visible g J F) (hi : ∀ p, dist Z.z p ≤ l → Inside Z h p)
    (hf : Enclosed Z l F f) (he : F.same x y) :
    f (splice ((place A b).raw h) ((place A b).atoms h) x y) = f y := by
  refine hf _ _ ⟨?_,?_⟩ ?_
  · intro i hp
    rw [Raw.Exchange.spin]
    split
    · rfl
    exact he.1 i hp
  · change F.code (Raw.Exchange.patch ((place A b).atoms h) x.2 y.2) y.2
    rw [patch A hv he.2]
    exact he.2
  intro i hd
  exact (Raw.Exchange.spin i).trans (ite_eq_left (((place A b).spin_mem i.property).mpr
    (hi _ hd)))

set_option maxHeartbeats 800000 in
include A in
theorem screen (ho : g.Order mask D) (hv : Visible g J F)
    (hc : History.Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (ht : Carries μ ξ K e.weight)
    (hb : Carries ν ξ K (fun _ => 1)) (he : ∀ u v, e.external u = e.external v)
    (hu : ∀ i ∈ e.terms, 0 < L.level i) (hf : Enclosed Z l F f) :
    let q := spots g J mask
    Raw.Screen Z D r l (panel σ b s q) (Spot.probes σ b s q (fun _ => ν)) μ J F a a θ f := by
  let q := spots g J mask
  have hq : ∀ i, (q i).Fits σ := fits g 1 mask J
  have hr := g.room 1 ho (Nat.zero_le R)
  refine Spot.screen hc hξ hk hq ?_ (fun _ _ h => ⟨(hr.apart h).raw,(hr.apart h).tree⟩) hv.adds
    ((g.mesh mask).spacing ho.split _) (fun _ hx _ hy => visit A ho hv hx hy) ?_
  · intro i _
    refine Spot.single ht hb _ (fun _ _ => he _ _) (disjoint_left.mpr fun j hj hg => ?_)
    exact (hu _ hj).not_ge ((forest_level hg).trans i.property.1)
  intro h _ _ hp hl hs hi
  exact swap A hv hξ hk ht he hl hs hi hp (fun _ _ => captured A hv hi hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
