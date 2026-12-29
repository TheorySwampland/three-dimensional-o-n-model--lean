module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Roof
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Cap
public import UniqueCFT.Conformal.Notch.Result
public import UniqueCFT.Entropy.TypeI.Annulus

/-! Recover the null-cut system from the measured physical net at one common refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open NonGaussian (betaChi)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Data before any null cut, test charge or good radius has been
selected. The positive and negative comparisons share one refinement. -/
structure Source (G : Ground H) (t : ℕ → ℝ) (V : Filter Light.Index) where
  unit : ‖G.vacuum‖ = 1
  motion : Kinematics G
  translation : Translation H
  covariant : translation.Covariant G.net.alg
  reflect : RailMotion G.net G.vacuum 0
  horizontal : HorizontalRemoval G.net
  propagate : Propagates G.net
  planar : PlanarLocal (planeNet G.net)
  rigid : PlanarRigid G.vacuum (planeNet G.net)
  circles : ∀ R : ℝ, 0 < R → CircleCover (planeNet G.net) R
  outer : Notch.Outer (planeNet G.net)
  split : TypeI.LocalSplit (planeNet G.net)
  pairs : Pairs G.vacuum (planeNet G.net) t V
  enlarged : Enlargement G.vacuum (planeNet G.net) t V

namespace Source

variable (q : Source G t V)

include q in
theorem compatible : Notch.Compatible (planeNet G.net) G.net := by
  intro A S ha hs hi
  rw [planeNet_open G.net ha]
  exact q.horizontal 0 A _ ha fun z hz _ => ⟨S,hs,hi (mem_image_of_mem _ hz),le_rfl⟩

def rail (s : ℝ) : RailMotion (Scale.units G.net s) G.vacuum 1 :=
  Scale.motion (Scale.translated_motion q.motion q.reflect (exp s))

variable [TopologicalSpace.SeparableSpace H] [V.NeBot]

def cut (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) :
    CutData q.motion.system :=
  q.motion.cutData q.translation q.covariant
    (Notch.generic q.motion q.covariant q.unit q.planar (Scale.removable q.rigid q.horizontal)
      q.outer q.compatible (Notch.windows_of_isolated
        (Room.isolated (S := q.motion.system) hν rfl ht hV q.unit q.planar q.rigid
          (q.circles 1 one_pos) q.outer q.pairs q.enlarged)))

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
