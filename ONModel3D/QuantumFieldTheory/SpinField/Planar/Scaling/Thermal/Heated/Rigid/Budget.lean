module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The one-sided heat budget bounds the reading of a bond at the
origin uniformly in the separated outer pair. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Filter MeasureTheory NonGaussian
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {t η ε s : ℝ} {d : Heat.Kernel.Position} {N : ℕ}

structure Annulus (N : ℕ) (s : ℝ) (d : Heat.Kernel.Position) : Prop where
  left : radius d.1 ∈ Set.Icc (s/(N+1)) (s*(N+1))
  right : radius d.2 ∈ Set.Icc (s/(N+1)) (s*(N+1))
  gap : radius (d.1-d.2) ∈ Set.Icc (s/(N+1)) (s*(N+1))

def Annulus.table (a : Annulus N s d) : Table N s where
  n := 0
  size := Nat.zero_le _
  x := fun _ => 0
  d := fun _ => 0
  factors := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  cutoff i := Fin.elim0 i
  left := d.1
  right := d.2
  first := a.left
  second := a.right
  gap := a.gap

theorem Annulus.distinct (a : Annulus N s d) (hs : Far N s) : d.1 ≠ d.2 :=
  (hs.separated a.table (z := 0) (by simp; positivity)).1

theorem Annulus.off (a : Annulus N s d) (hs : Far N s) : 0 ∈ Heat.Sensor.off d :=
  (hs.separated a.table (z := 0) (by simp; positivity)).off hs.positive (margin_pos N)
    (Metric.mem_closedBall_self (by simp))

theorem consistent (b : Insertion.Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (ht : 0 < t) (hg : Reheat.Strict (profile P) η) : Heat.Consistent ν S p Q := by
  obtain ⟨_,_,hC,hflow⟩ := b.flow
  have ha := Dose.Recovery.annularSource b.free hS b.nonzero b.measured
  obtain ⟨_,hG⟩ := Equator.Rigid.Growth.of_twist b.free Current.bounded_twist
  exact (Exterior.fixedOrder b.free b.nonzero ha hC hflow).consistent b.free hS b.nonzero
    b.recovers b.oneArm (.of_forall (forests b)) ht h hG hg

theorem sensor_bound (b : Insertion.Base ν S hS p)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (N : ℕ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ d, Annulus N s d →
      |Heat.Sensor.density h d 0 0| ≤ C * s ^ (-3+ε) := by
  have he := b.insertion h ht
  have ha := Insertion.Difference.tests b h ht he N
  obtain ⟨_,_,hd⟩ := b.recovers.detected b.free b.nonzero h.cluster
  have hf := consistent b h ht hg
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have hl := ha.localWindow he hf b.free hS b.nonzero b.recovers hd ht hz hg.relative
  obtain ⟨C,hC,hb⟩ := hl.estimate b.free hS b.nonzero hT ht hg.relative hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_far N] with s hs hs' d a
  have h₀ : ‖(0 : Point 2)‖ ≤ N+3 := by simp; positivity
  let x := a.table.sensor he hs' 0 h₀
  have hx : x ∈ Direction.observations he N s := ⟨hs',a.table,0,h₀,rfl⟩
  exact hs _ ⟨_,⟨x,hx,rfl⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
