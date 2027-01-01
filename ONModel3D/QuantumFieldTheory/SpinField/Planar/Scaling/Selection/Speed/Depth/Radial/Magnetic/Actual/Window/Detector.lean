module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Expansion

/-! Use genuine probability laws in the trajectory equations.
Then the potential coordinate of the visit is exactly the observed
detector gap, including on the interior varying layers. -/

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

theorem visit (hn : Large l a (Weight.actual w J))
    (he : Row.Estimates l a F (gap D p z) h.change) :
    Base.Visit t ((Test.tests A).cylinders.operator D) l a y (gap D p z) (laws P) := by
  obtain ⟨d,hd⟩ := h.reports Q
  let H : ∀ s i, (Reading.reports cubes Q p s i).Control
      (Chain.Scale.Report.weight d 2) (Test.cost (d 2)) :=
    fun s i => Test.control _ (p s i) d
  refine ⟨?_,Test.detector_input Q P H h.positive hd D,Test.input Q P H h.positive hd,
    (he.expands h.positive hn).taylor Q h.step (fun s i => (P s i).law_one) ?_⟩
  · intro j
    apply IsBigO.of_bound 0
    filter_upwards with s
    change ‖(Test.tests A).cylinders.operator D ((P s 0).law - (Q s 0).law) -
      gap D p z s 0‖ ≤ _
    rw [map_sub,Detection.Cylinders.operator_apply,Detection.Cylinders.operator_apply,
      Sample.entries_eq,Sample.entries_eq,gap,Detector.read,Detector.read,sub_self,norm_zero,zero_mul]
  intro i j
  apply IsBigO.of_bound 0
  filter_upwards with s
  rw [Linked.change,Pi.sub_apply,Pi.sub_apply,add_sub_cancel,sub_self,norm_zero,zero_mul]

include h in
omit [Nonempty A] in
theorem input :
    ∀ᶠ s in l, ‖gap D p z s 0‖ ≤ a s := by
  filter_upwards [h.speed.pos] with s hp
  exact le_add_of_nonneg_right (pow_nonneg hp.le _)

theorem accurate (hn : Large l a (Weight.actual w J))
    (he : Row.Estimates l a F (gap D p z) h.change)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R) :
    ∀ᶠ n in atTop, ∀ i : Position l a,
      (fun s => gap D p z s (i.val s) - jet (direction R i.val) n y s)
        =O[l] fun s => a s^n := by
  have along := hr.trajectory a y (gap D p z) (laws P) h.positive hn (input h)
    (visit h hn he) (fun i => .of_forall fun s => (P s (i.val s)).law_one)
  filter_upwards [Trajectory.accurate h.positive along] with n hs i
  refine IsBigO.trans ?_ (hs i)
  refine IsBigO.of_bound 1 ?_
  filter_upwards with s
  rw [one_mul]
  rw [direction_jet]
  rw [Prod.norm_def]
  exact le_max_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
