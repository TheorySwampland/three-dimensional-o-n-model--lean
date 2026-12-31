module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Subtree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pins

/-! The local supports are closed under dependencies of the ordered
kernel. Equality in the translated box fixes every such kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

open Raw (Panel Pair)
open Raw.Exchange (Aligned splice Fits Carries block)
open Sweep (State Status)
open March (mark Active Zone Closed)
open Shield.Tree (Balls)

variable {T E : Type}  [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}


open Raw.Exchange (Within Access Free Box beyond)
open Raw (Probe earlier priorState)
open StatisticalMechanics

variable {N : Station B P} {H : Evidence (∀ i, A i)} {t : T} {L : Frontier.Layout T}

open Frontier (Region)
open LayerBridge.Exterior (read)

variable {r₀ k : ℕ} {d c : ℝ} {u : Region L I r₀}

theorem seen (h : D.Adds (total A S (u.marks t)))
    (hr : ∀ j ∈ S, j - u.x t ∈ box (u.radius t)) : u.Sees t D :=
  ⟨fun j hj => hr j (h.1 hj),h.2⟩

theorem fits [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] {K : Ordered I A (Pattern 2 Λ)}
    {S : T → Finset Site} {H : T → Evidence (∀ i, A i)}
    (hk : B.Feeds K) (h : ∀ i, Subtree B (S i) (u.marks i) (H i))
    (hr : ∀ i, ∀ j ∈ S i, j - u.x i ∈ box (u.radius i)) :
    u.Fits (read Λ) K := by
  constructor
  · intro i η j hj x y he
    apply hk _ (η,x) (η,y)
    refine ⟨fun v hv => ?_,fun _ _ => rfl⟩
    change B.letter v (x v) (y v)
    rw [he v ((h i).child _ _ hv hj)]
    exact (B.equiv v).refl _
  intro i j hj σ τ he
  funext w
  apply hk _ (_,w) (_,w)
  refine ⟨fun v _ => (B.equiv v).refl _,fun v hv => ?_⟩
  change σ (-u.x i + v.val) = τ (-u.x i + v.val)
  rw [neg_add_eq_sub]
  exact he _ (hr _ _ (((h i).raw _ _ hv).mp hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
