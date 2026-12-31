module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.End

/-! At a graded cut the parent atom and its inputs may lie on
different sides. The initial tests only have to be preserved when
the labels on those crossing edges actually agree. -/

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


open Raw.Exchange (Aligned splice Fits Carries block)
variable {B : Board Λ A} {U V : Finset Site} {Q : Ports (∀ i, A i)} {Y Y' C : Type}
    {f : (∀ i, A i) → Y} {g : Y → Y'} {c : (∀ i, A i) → C}

structure Sewn (B : Board Λ A) (Q : Ports (∀ i, A i)) (U V S : Finset Site)
    (R : Finset I) : Prop where
  inner : ∀ x y, B.Cross S R x y → ∀ j ∈ U, Q.all j (patch R x.2 y.2) y.2
  outer : ∀ x y, B.Cross S R x y → ∀ j ∉ V, Q.all j (patch R x.2 y.2) x.2
  kept : ∀ x y, B.Cross S R x y → ∀ j ∈ V \ U, Q.visible j x.2 y.2 →
    Q.kept j (patch R x.2 y.2) y.2

theorem Sewn.swap (h : Sewn B Q U V S R) (ht : Q.Test U V f c g)
    (hc : B.Cross S R x y) (he : g (f x.2) = g (f y.2)) :
    f (patch R x.2 y.2) = f x.2 ∧ g (f (patch R y.2 x.2)) = g (f y.2) ∧
    c (patch R x.2 y.2) = c y.2 := by
  have hg := ht.short _ _ (h.inner x y hc)
    (fun j hj => h.kept _ _ hc _ hj (ht.visible _ _ he j hj))
  have hg' := ht.short _ _ (h.inner y x hc.symm)
    (fun j hj => h.kept _ _ hc.symm _ hj (ht.visible _ _ he.symm j hj))
  exact ⟨ht.long _ _ (hg.trans he.symm) (h.outer x y hc),hg'.trans he,ht.center _ _ (h.inner x y hc)⟩

open Raw (Panel Pair)
open Sweep (State Status)
open March (mark Active Zone Closed)
open Shield.Tree (Balls)

variable {T E : Type} [Fintype T] [MetricSpace E]
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}

open MeasureTheory StatisticalMechanics NonGaussian

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {K : Ordered I A (Pattern 2 Λ)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N : Station B P} {d : Bias B} {w : Raw.Weight Λ (∀ i, A i)}

theorem sewn_end (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (ht : Carries w ν K d.weight) (hc : Closed Z s)
    (hw : Wall P Z s S Λ) (h : Guard N s R)
    (hp : Pair P J (.record f) (.record (g ∘ f)) a a s x y)
    (hq : Q.Test U V f c g) (hr : Sewn B Q U V S R)
    (hb : ∀ u v : Draw Λ (∀ i, A i), g (f u.2) = g (f v.2) → Shared P s u v → B.Cross S R u v)
    (he : ∀ u v, d.external (splice S R u v) = d.external u) :
    Frontier.Compare (w.posterior (P.stage (.record f) s) x)
      (w.posterior (P.stage (.record (g ∘ f)) s) y) (c ∘ Prod.snd) 0 := by
  let D := Evidence.record f
  let F := Evidence.record (g ∘ f)
  have eq (u v : Draw Λ (∀ i, A i)) (hu : D.same a u) (hv : F.same a v) :
      g (f u.2) = g (f v.2) :=
    (congrArg g hu.2).trans hv.2.symm
  have same (u v) (hu : (P.stage D s).same x u) (hv : (P.stage F s).same y v) :
      g (f u.2) = g (f v.2) :=
    eq _ _ (hp.left.trans ((P.prior _ _).same hu)) (hp.right.trans ((P.prior _ _).same hv))
  have cross (u v) (hu : (P.stage D s).same x u) (hv : (P.stage F s).same y v) :=
    hb u v (same u v hu hv) (shared hp hu hv)
  have align : Aligned D F x y S :=
    ⟨fun _ _ => Iff.rfl,fun _ _ hi => (notMem_empty _ hi).elim⟩
  have fit : Fits (P.stage D s) (P.stage F s) x y S R K :=
    ⟨hw.aligned hp align,hw.collar_matched hc hp,
      fun u v hu hv => h.stage (cross _ _ hu hv) (shared hp hu hv) hu
        (hr.swap hq (cross _ _ hu hv) (same u v hu hv)).1,
      fun u v hu hv => h.stage (cross _ _ hu hv).symm (shared hp hu hv).flip hv
        (hr.swap hq (cross _ _ hu hv) (same u v hu hv)).2.1,
      fun _ _ hu hv => ⟨(cross _ _ hu hv).rows hk,(cross _ _ hu hv).symm.rows hk⟩⟩
  have swap := fit.trade (a := c ∘ Prod.snd) hν ht ht
    (fun u v hu hv => d.pair (cross _ _ hu hv) (he _ _) (he _ _))
    (fun u v hu hv => (hr.swap hq (cross _ _ hu hv) (same _ _ hu hv)).2.2)
  exact swap.compare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
