module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Cover

/-! The local comparison exchanges the complete inner reading.
The extra pins of the long record stay on the far side. -/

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

variable {T E : Type} [Fintype T] [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}

open MeasureTheory StatisticalMechanics NonGaussian

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {K : Ordered I A (Pattern 2 Λ)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N : Station B P} {d : Bias B} {w : Raw.Weight Λ (∀ i, A i)}
    {M : Position N Z} {r : ℝ} {C : Type} {c : Draw Λ (∀ i, A i) → C}

theorem interior (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (ht : Carries w ν K d.weight) (hc : Closed Z s) (hl : March.Legal Z r s)
    (hp : Pair P J D F a a s x y) (h : F.Adds D)
    (hpins : ∀ i : ↥Λ, i.val ∈ M.raw s → i.val ∈ D.pins → i.val ∈ F.pins)
    (hcode : ∀ u v, F.code u v → D.code u v)
    (hfixed : ∀ u v : Draw Λ (∀ i, A i), F.same u v →
      F.code u.2 (patch (M.atoms s) u.2 v.2))
    (hb : M.Cover s F)
    (he : ∀ u v, d.external (splice (M.raw s) (M.atoms s) u v) = d.external u)
    (ha : ∀ u v, F.same u v → B.Cross (M.raw s) (M.atoms s) u v →
      c (splice (M.raw s) (M.atoms s) u v) = c v) :
    Frontier.Compare (w.posterior (P.stage D s) x)
      (w.posterior (P.stage F s) y) c 0 := by
  have eq (u v) (hu : D.same a u) (hv : F.same a v) : F.same u v :=
    (h.same hu).symm.trans hv
  have same (u v) (hu : (P.stage D s).same x u) (hv : (P.stage F s).same y v) :=
    eq _ _ (hp.left.trans ((P.prior _ _).same hu)) (hp.right.trans ((P.prior _ _).same hv))
  have cross (u v) (hu : (P.stage D s).same x u) (hv : (P.stage F s).same y v) :=
    hb.cross hc (same u v hu hv) (shared hp hu hv)
  have align : Aligned D F x y (M.raw s) :=
    ⟨fun i hi => ⟨hpins i hi,fun he => h.1 he⟩,
      fun i hi hd => (eq _ _ hp.left hp.right).1 i (hpins i hi hd)⟩
  have fit := (M.guard hl).fits hc (M.wall hl) hp align hk cross
    (fun u v hu hv => hcode _ _ (hfixed _ _ (eq u v hu hv)))
    (fun u v hu hv => hfixed _ _ (eq u v hu hv).symm)
  exact (fit.trade hν ht ht
    (fun u v hu hv => d.pair (cross _ _ hu hv) (he _ _) (he _ _))
    (fun u v hu hv => ha _ _ (same _ _ hu hv) (cross _ _ hu hv))).compare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
