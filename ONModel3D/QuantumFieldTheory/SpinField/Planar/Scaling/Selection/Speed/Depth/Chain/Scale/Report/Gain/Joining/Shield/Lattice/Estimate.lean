module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Localized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Initial

/-! Turn the exact physical pricing and the two list estimates into
the required annulus bound at any selected mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)

variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L s.length ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}
    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L s.length ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

open Layer (Target Mask selectedPrefix)
open Frontier.Letter.Physical (extract)
open Raw (Evidence)
variable {h e : ℕ} {Q : Ports (L.State B U)}
    {E Y C : Type} {f : L.State B U → Y} {k₀ : Y → E} {f₀ : L.State B U → C}
    {τ : Target L b₀ s h (Trace.window v z) Q}
    {tag : Mask n}

variable {g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ}
    {u₀ w₀ : Query L s.length ℓ (h+1) v R (axis 1 z)}
    {D₀ : Frontier.Layout (Query L s.length ℓ (h+1) v R (axis 1 z))}

open Layer (rangeTo mem_rangeTo)
open Layer.Spot (Visit Schedule)

open Layer (Bias)
open Layer.Sensor (board)
open Layer.Spot (probes Priced localized)
open Raw (Weight Draw)
open Frontier (Ordered)
open MeasureTheory NonGaussian
open Real (exp)
open History (Disclosure)
variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {μ ν : Weight L.region (L.State B U)} {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)} {fee : Bias (board σ b₀)}
    {T : Type} {A₀ ε θ δ₀ : ℝ} {n₀ : ℕ}

structure Estimates (q : T → Spot L s.length) (σ : Sensor L) (b₀ : U → B)
    (D : Frontier.Layout T) (μ ν : Weight L.region (L.State B U))
    (θ ε δ₀ : ℝ) : Prop where
  reserve : ∃ A₀ n₀, Frontier.Reserve D μ.law ν.law δ₀ A₀ n₀
  lists : ∀ C,
    let X := Raw.survey (probes σ b₀ s q (Layer.Spot.reweight D μ ν)) θ C
    Frontier.Deep X D μ.law ν.law ε δ₀ ∧ Frontier.Sparse X D μ.law ν.law ε δ₀
  first : ∀ i, D.level i ≤ D.last →
    (∫ x, (probes σ b₀ s q (Layer.Spot.reweight D μ ν) i).first x
      ∂(Layer.Spot.reweight D μ ν i).law) ≤ ε

variable [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]

set_option maxHeartbeats 1200000 in
theorem estimate (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (ht : τ.Outer)
    (c : Choice R (ranks s.length R) m₀ α δ β)
    (hd : Jump m R (ranks s.length R) m₀ d)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b₀).Feeds K) (hn : Layer.Delete.Neutral (rangeTo L (h+1)) μ ξ K fee)
    (hp : Priced (s := s) (g₀.dossier d (marked τ.mask))
      (g₀.planAt c (marked τ.mask) k d) fee ξ K μ ν)
    (ha : Estimates (s := s) (g₀.dossier d (marked τ.mask)) σ b₀
      (g₀.planAt c (marked τ.mask) k d) μ ν (theta R) (exp (-(β*R))) (gain R δ))
    (he : 9*e ≤ 8*v) (hv : 512*span R (ranks s.length R) m₀ ≤ v) :
    Joining.Deep (Raw.marginal μ) Q z e v
      (Projection.costAt (decay R (ranks s.length R) m₀) (coefficient α) v) := by
  let mask : Issue L s.length → Prop := marked τ.mask
  let F := folder c g₀.positive g₀.raised mask
  let D := course F (h+1-k) (h+1+1-d)
  have ho : g₀.Order mask D := g₀.order_at c mask _ _
  let u := g₀.room d ho (Nat.zero_le R)
  let E := renewal c g₀.positive (g₀.raised (n := s.length)) mask
    (fun i => i.property.1) hd
  have hs : Priced (s := s) (g₀.dossier d mask) D fee ξ K μ ν :=
    ⟨hp.tilted,hp.base,hp.scalar,hp.lower⟩
  obtain ⟨A₀,n₀,hr⟩ := ha.reserve
  intro X₁ Y₁ Z₁ _ f a g₁ h₁
  refine localized (T := Query L s.length ℓ (h+1) v R (axis 1 z)) (A := L.Index)
    (Y := directory L ℓ (h+1) g₀.positive) (F := F) (M := g₀.mesh mask) (s := s)
    (L := L) (q := g₀.dossier d mask) (σ := σ) (b := b₀) (pivot := h+1-k)
    (last := h+1+1-d) (μ := μ) (ν := ν) (Q := Q) (j := z) (z := axis 1 z) (use := seek τ.mask) c E u hs hn hc hξ hk
    (fun _ => g₀.fits _) he hv (g₀.plan_zero c mask hv) (fun i => g₀.small i.property.1)
    (fun i => i.property.2.trans (scope_le v R (size_pos ..)))
    (g₀.positive_level c mask) (g₀.plan_height c mask)
    (g₀.start d m₀ τ ht hc (by omega) ho) ?_ hr (fun C => (ha.lists C).1)
    (fun C => (ha.lists C).2) ha.first f a g₁ h₁
  exact fun i hi => g₀.repeatAt b₀ hc ho hd i (g₀.plan_stop c mask i hi) _

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
