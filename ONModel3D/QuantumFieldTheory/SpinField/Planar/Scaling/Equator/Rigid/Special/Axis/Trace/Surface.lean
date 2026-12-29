module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Section

/-! The physical surface on the nested grid. Its time translation,
reflection and disk algebras are fixed before the wedge experiment.
In particular, causal propagation and spatial rotations need no
independent assumptions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter MeasureTheory Critical Critical.Interaction Collision NonGaussian
open Equator.Loop.Time
open Light.Plane (Hilbert nested_le origin localNet)
open Lower.Surface (Generation ExteriorTest Speed)
open Recovery.Plane.Cone.Physical (translation translation_vacuum translation_time)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet Propagates RailMotion)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : State} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

/-- Local properties of the actual clock on a single nested mesh. -/
structure Grid (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) : Prop where
  generation : Generation hν (nested_le U hW) ht
  exterior : ExteriorTest hν (nested_le U hW) ht
  cyclic : ∀ D, IsOpen D → D.Nonempty →
    Cyclic (localNet hν (nested_le U hW) ht D) (origin hν (nested_le U hW) ht)
  speed : Speed (translation hν hW ht) (localNet hν (nested_le U hW) ht)

namespace Grid

variable {hν : IsFreeBoundaryState betaChi ν}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {ht : Tendsto t U atTop}
    (g : Grid hν hW ht)

def surface : Ground (Hilbert hν (nested_le U hW) ht) :=
  Lower.Surface.openGround (Lower.Surface.ground g.speed g.generation.generated
    (translation_vacuum hν hW ht) g.cyclic)

theorem covariant : (translation hν hW ht).Covariant g.surface.net.alg :=
  (Recovery.Plane.Cone.Physical.spatial hν hW ht).covariant g.generation.generated

def rail : RailMotion g.surface.net g.surface.vacuum 0 :=
  (Lower.Symmetry.Flip.reflection hν hW ht).rail g.generation.generated

theorem plane {D : Set ℂ} (hd : IsOpen D) :
    planeNet g.surface.net D = localNet hν (nested_le U hW) ht D :=
  Lower.Surface.plane_eq g.surface.locality
    (Lower.Surface.open_compatible _ g.generation.generated)
    (Lower.Surface.outer g.generation g.exterior g.cyclic) hd

theorem propagates : Propagates g.surface.net := by
  apply Vacuum.propagates g.covariant
  intro D O hd ho h
  rw [g.plane hd]
  exact Lower.Surface.open_compatible (translation hν hW ht) g.generation.generated hd ho h

theorem primary {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hu : (U : Filter ℕ) ≤ atTop)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (g : Grid hν hW (ht.mono_left hu))
    (K : Kinematics g.surface) (hD : DiskLaw g.surface) (hY : Rays g.surface)
    (hp : p ≠ 0) (hlo : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q)) :
    Scales Q (q/2) ∧ Equator.Law.dimension p Q = q/2 ∧ (∀ t, Orbit.timeAct p t Q = Q) ∧
      Conformal (Magnetic.kernel Q) (q/2) ∧ Q ∈ primaryLaws ν S p := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  obtain ⟨_,hV,hR⟩ := Margin.rotations K g.rail
  exact Trace.primary hν hS ha hl hu (nested_le U hW) ht (fun n => Real.exp_neg (t n))
    rfl g.covariant (translation_time hν hW (ht.mono_left hu))
    (fun _ _ _ => (g.plane Metric.isOpen_ball).ge) K hD g.propagates hY hV hR hp hlo hhi hy hd

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
