module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Estimate

/-! After applying an arbitrary bounded test to each cube,
the full response on a moving layer computes the change of
the true letter law to every finite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    (h : Linked l w m K u κ D p z)

local notation "a" => size D p z w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "P" => Test.samples h.lower h.target.floor
local notation "t" => Row.base Q (Row.rows w J F) (D.pull K)
local notation "y" => fun s => gap D p z s 0
variable {L : ℕ → ℕ} {f : ∀ s, (↥(box (L s)) → A) → ℝ}

include h in
theorem gap_input (i : Position l a) :
    Input l a (fun s => gap D p z s (i.val s)) := by
  obtain ⟨d,hd⟩ := h.reports Q
  let H : ∀ s i, (Reading.reports cubes Q p s i).Control
      (Chain.Scale.Report.weight d 2) (Test.cost (d 2)) :=
    fun s i => Test.control _ (p s i) d
  exact Test.detector_input Q P H h.positive hd D i

omit [BorelSpace A] in
theorem at_layer {i : Position l a} {s : ℕ}
    (hi : (i.val s).natAbs ≤ Weight.actual w J s)
    (he : Kernel.functional (layer (R s)) (i.val s) =
      (Row.rows w J F s (i.val s)).terms.comp (direction R i.val s))
    (L : ℕ → ℕ) (f : ∀ s, (↥(box (L s)) → A) → ℝ) (n : ℕ) :
    evaluate (L s) (f s) (jet R n y s (i.val s)).2 =
      jet (fun s => (functional F (fun t' => move (i.val t') t') L f s).comp (direction R i.val s))
        n y s := by
  rw [← functional_jet R i.val n y s,← Green.observe_jet
    (fun s => evaluate (L s) (f s)) (fun s => Kernel.functional (layer (R s)) (i.val s))]
  simp only [jet,Green.observe,he,Orbit.observe_comp,Row.rows,Row.index,ite_eq_left hi]
  rfl

set_option maxHeartbeats 1200000 in
theorem local_error (hF : Prices g F) (hw : PositiveScale g w)
    (hJ : Depth.Common g w J) (hl : l ≤ g)
    (he : Row.Estimates l a F (gap D p z) h.change)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ i : Position l a, ∀ {L : ℕ → ℕ},
    Slow l a (fun s => (L s:ℝ)) → ∀ f : ∀ s, (↥(box (L s)) → A) → ℝ,
    (∀ᶠ s in l, ∀ x, |f s x| ≤ 1) →
    (fun s => evaluate (L s) (f s) (h.change s (i.val s) - (jet R n y s (i.val s)).2))
      =O[l] fun s => a s^N := by
  have hn := Row.interior hw hJ hl h.positive h.length
  filter_upwards [accurate h hn he hr,eventually_gt_atTop N] with n hs hN i L hL f hf
  have hcol := column hx hr h.positive hn i
  have hdir := mild hr.growth h.positive i
  have hfun := controlled h.positive hF (Ray.shift hw hJ hl h i) hL hf
  have hq := quote_test h.positive he i hL hf n
  have he' := substitute h.positive hdir hfun (direction_zero hr.zero i.val) (input h)
    (gap_input h i) (hs i) hN hq
  refine he'.congr' ?_ EventuallyEq.rfl
  filter_upwards [hcol,hn.inside h.positive i] with s hc hi
  rw [map_sub,at_layer hi hc L f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
