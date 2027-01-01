module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Cover

/-! At a closed interface the weighted two-sample exchange
preserves the pinned angles, the observed words, and every
record already added to either history. -/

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

set_option maxHeartbeats 600000 in
theorem swap (hv : Visible g J F) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (ht : Carries μ ξ K e.weight)
    (he : ∀ u v, e.external u = e.external v)
    (hl : Legal Z r h) (hc : Closed Z h)
    (hi : ∀ p, dist Z.z p ≤ l → Inside Z h p)
    {G : Query L s.length ℓ 0 v R o → Draw L.region (L.State B U) → ℝ}
    (hp : Raw.Pair (panel σ b s (g.dossier 1 mask)) G J F a a h x y)
    (hf : ∀ u v, F.same u v →
      f (splice ((place A b).raw h) ((place A b).atoms h) u v) = f v) :
    let P := panel σ b s (g.dossier 1 mask)
    Frontier.Compare (μ.posterior (P.stage J h) x) (μ.posterior (P.stage F h) y) f 0 := by
  let P := panel σ b s (g.dossier 1 mask)
  let M := place A b
  have eq (u v) (hu : J.same a u) (hv' : F.same a v) : F.same u v :=
    (hv.adds.same hu).symm.trans hv'
  have same (u v) (hu : (P.stage J h).same x u) (hv' : (P.stage F h).same y v) : F.same u v :=
    eq _ _ (hp.left.trans ((P.prior _ _).same hu)) (hp.right.trans ((P.prior _ _).same hv'))
  have cross (u v) (hu : (P.stage J h).same x u) (hv' : (P.stage F h).same y v) :=
    (cover (b := b) A hv hi).cross hc (same _ _ hu hv') (shared hp hu hv')
  have fit := (M.guard hl).fits hc (M.wall hl) hp (align (b := b) A hv hp.left hp.right)
    hk cross (fun u v hu hv' => by
      rw [patch (h := h) (b := b) A hv (eq u v hu hv').2]
      exact J.equiv.refl _) (fun u v hu hv' => by
        rw [patch (h := h) (b := b) A hv (eq u v hu hv').symm.2]
        exact F.equiv.refl _)
  exact (fit.trade hξ ht ht (fun _ _ hu hv' =>
    e.pair (cross _ _ hu hv') (he _ _) (he _ _))
    (fun _ _ hu hv' => hf _ _ (same _ _ hu hv'))).compare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
