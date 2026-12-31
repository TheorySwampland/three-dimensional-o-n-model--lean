module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Window

@[expose] public section
noncomputable section

/-! Positive magnetic readings, including singular plane traces,
form a closed cone in the vacuum square space. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Collision (Window)
open Collision.Mirror (window_reflect reflect)
open Sphere.Probe (sum_window smul_window)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Rigid.Special.Axis.Margin (slabTest slabTest_compact slabTime_nonneg)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ A : ℝ} {F : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

/-- Closure is in the vacuum norm, independently of the later source. -/
def Positive (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (X : Lp ℝ 2 Q.toMeasure) :=
  X ∈ closure {x | ∃ f : RealTest, Window f ∧ Level.reading hu f = x}

theorem Positive.closed (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) :
    IsClosed {x | Positive hu x} := isClosed_closure

theorem Positive.window (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {f : RealTest} (hf : Window f) : Positive hu (Level.reading hu f) :=
  subset_closure ⟨f,hf,rfl⟩

theorem Positive.limit (h : Positive hu X) :
    ∃ f : ℕ → RealTest, (∀ n, Window (f n)) ∧
      Tendsto (fun n => Level.reading hu (f n)) atTop (𝓝 X) := by
  obtain ⟨a,ha,hl⟩ := mem_closure_iff_seq_limit.mp h
  choose f hf he using (show ∀ n, ∃ g : RealTest, Window g ∧ Level.reading hu g = a n from ha)
  exact ⟨f,hf,hl.congr fun n => (he n).symm⟩

theorem Positive.add (h : Positive hu X) (g : Positive hu Y) : Positive hu (X+Y) := by
  obtain ⟨f,hf,hl⟩ := h.limit
  obtain ⟨b,hb,hm⟩ := g.limit
  refine (closed hu).mem_of_tendsto (hl.add hm) (.of_forall fun n => ?_)
  rw [show Level.reading hu (f n) + Level.reading hu (b n) = Level.reading hu (f n+b n)
    from (map_add (Stack.readLinear hu) _ _).symm]
  exact window hu (sum_window (hf n) (hb n))

theorem Positive.smul (h : Positive hu X) (ha : 0 ≤ A) : Positive hu (A • X) := by
  obtain ⟨f,hf,hl⟩ := h.limit
  refine (closed hu).mem_of_tendsto (hl.const_smul A) (.of_forall fun n => ?_)
  rw [show A • Level.reading hu (f n) = Level.reading hu (A • f n)
    from (map_smul (Stack.readLinear hu) _ _).symm]
  exact window hu (smul_window ha (hf n))

theorem Positive.turn (h : Positive hu X)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Positive hu (Lp.compMeasurePreserving _ hz X) := by
  obtain ⟨f,hf,hl⟩ := h.limit
  let U := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hz
  refine (closed hu).mem_of_tendsto ((U.continuous.tendsto _).comp hl) (.of_forall fun n => ?_)
  have he : U (Level.reading hu (f n)) = Level.reading hu (reflect 0 (f n)) := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hz).trans
      ((hz.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (f n))).trans ?_))
    refine EventuallyEq.trans (.of_forall fun w => ?_) (reading_ae hu _).symm
    exact congrArg (c * ·) (zeroMirror_component w 0 (f n))
  change Positive hu (U (Level.reading hu (f n)))
  rw [he]
  exact window hu (window_reflect (hf n) 0)

theorem Positive.double (h : Positive hu X)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Positive hu (Polar.doubled hz X) := h.add (h.turn hz)

theorem Positive.upper (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Upper (3-Δ) A F)
    (hx : DensityReads hu (future.indicator F) X) : Positive hu X :=
  (closed hu).mem_of_tendsto (hx.limit hd h.exhaust)
    (.of_forall fun n => window hu (h.exhaust.window n))

theorem Positive.ray {ψ : Critical.Rotation.Plane → ℝ}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (h : RayReading hm c ψ X) (hp : ∀ p, 0 ≤ ψ p) : Positive hu X := by
  obtain ⟨_,hh,_⟩ := id h
  refine (closed hu).mem_of_tendsto (h.limit hu hh.smooth hh.compact) (.of_forall fun n =>
    window hu ?_)
  exact ⟨slabTest_compact n _ _,fun _ => mul_nonneg (slabTime_nonneg _ _) (hp _)⟩

theorem Positive.tame (h : Positive hu X) (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) :
    ∃ σ : ℝ, 0 < σ ∧ Tame Q.toMeasure rate σ X := by
  obtain ⟨f,hf,hl⟩ := h.limit
  refine ⟨‖X‖+1,by positivity,(Polar.tame_closed _ _).mem_of_tendsto hl ?_⟩
  filter_upwards [hl.norm.eventually_lt_const (lt_add_one ‖X‖)] with n hn
  exact (window_tame hu hr (by positivity) (hf n) ((reading_sq hu _).symm.trans_le
    (pow_le_pow_left₀ (norm_nonneg _) hn.le 2))).congr (reading_ae hu _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward
end
