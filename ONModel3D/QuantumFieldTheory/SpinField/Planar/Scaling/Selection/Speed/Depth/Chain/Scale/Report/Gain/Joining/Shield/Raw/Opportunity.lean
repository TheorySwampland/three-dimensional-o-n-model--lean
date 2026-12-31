module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Stitch

/-! A compatible local splice supplies both the posterior comparison
and the common single disclosure. The local prediction uses its own
reference weight, possibly without the microscopic tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Ordered)
open scoped Classical ENNReal

variable {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {R : Finset I} {K : Ordered I A (Pattern 2 Λ)}
    {D F : Evidence (∀ i, A i)} {x y u v : Draw Λ (∀ i, A i)}

namespace Exchange


variable {J : Evidence (∀ i, A i)} {V : Probe Λ (∀ i, A i)}
    {w : Weight Λ (∀ i, A i)} {f g : Draw Λ (∀ i, A i) → ℝ≥0∞}

variable {T : Type} [Fintype T] {P : Panel T (∀ i, A i)} {s : Sweep.State T} {i : T}
    {Q : T → Probe Λ (∀ i, A i)}

omit [∀ i, Nonempty (A i)] in
theorem measurable_splice (S : Finset Site) (R : Finset I) (u : Draw Λ (∀ i, A i)) :
    Measurable (splice S R u) := by
  have hp : Measurable (pin (Λ \ S) u) :=
    (measurable_pin _).comp measurable_prodMk_left
  exact hp.fst.prodMk ((measurable_of_finite (patch R u.2)).comp measurable_snd)

def fill (ha : Access (Λ := Λ) D V.known S R)
    (hu : Within (Λ := Λ) J S R) (x : Draw Λ (∀ i, A i)) :
    Fill D V.known J x where
  paste := splice S R x
  measurable := measurable_splice _ _ _
  prior _ h := ha.keep h
  next _ _ := hu _ _

structure Correct (V : Probe Λ (∀ i, A i)) (J : Evidence (∀ i, A i))
    (w : Weight Λ (∀ i, A i)) (S : Finset Site) (R : Finset I) : Prop where
  inner : Within (Λ := Λ) V.known S R
  home : Within (Λ := Λ) J S R
  read : V.read = (V.known.join J).reading
  equal : ∀ D : Evidence (∀ i, A i), Access (Λ := Λ) D V.known S R →
    ∀ x, (block S R).Trades w V.ref (D.join V.wall) V.wall x x V.read.view

theorem Box.correct (h : Box V S R K) (hν : IsFreeBoundaryState betaChi ν)
    (hw : Carries w ν K f) (hv : Carries V.ref ν K g)
    (hf : ∀ u v, V.wall.same u v →
      f (splice S R u v)*g (splice S R v u) = f u*g v)
    (he : Within (Λ := Λ) V.known S R) (hu : Within (Λ := Λ) J S R)
    (hr : V.read = (V.known.join J).reading) :
    Correct V J w S R := by
  refine ⟨he,hu,hr,fun D ha => h.trade ha hν hw hv hf ?_⟩
  intro a b _
  rw [hr,Evidence.view_eq,Evidence.same_join]
  exact ⟨(he a b).symm,(hu a b).symm⟩

omit [∀ i, Nonempty (A i)] in
theorem Correct.compare (h : Correct V J w S R) (ha : Access (Λ := Λ) D V.known S R)
    (hd : V.known.Adds D) (x : Draw Λ (∀ i, A i)) :
    Local V w D x where
  known _ he := hd.same he
  equal y _ _ hf hr := (h.equal D ha y).equal hf hr

omit [∀ i, Nonempty (A i)] in
theorem Correct.ready (h : Correct (Q i) (P.one i) w S R)
    (ha : Access (Λ := Λ) (P.stage D s) (Q i).known S R)
    (hb : Access (Λ := Λ) (P.stage F s) (Q i).known S R)
    (hd : (Q i).known.Adds (P.stage D s))
    (he : (Q i).known.Adds (P.stage F s))
    (hc : (Q i).known.same x y) :
    Nonempty (Ready P D F s x y i Q w) :=
  Raw.ready hc (h.compare ha hd x) (h.compare hb he y)
    (fill ha h.home x) (fill hb h.home y) h.read

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
