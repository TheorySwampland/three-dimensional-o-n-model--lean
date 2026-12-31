module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Orbit

/-! The same word pairing is used at every intermediate depth and
at the attracting report. Its continuity does not require uniform
control of the support of the queried cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Network.Flow (Wide)
open Network.Flow.Slot (Mass)
open Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {κ A : Type} {F : Network.Flow.Frame κ} {u : ℝ}
local notation "X" => Network.Table.Map F.Tone
local notation "Y" => (A → Mass F u)

variable (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2) (η : Wide) (o : F.Tables)

def cylinder (x : X) (y : Y) : Reference.Table A :=
  fun s a => read hA hu η o x (alphabet hA hp hu η y ⟨s,a⟩)

theorem continuous_cylinder (x : X) (s : Finset Site) (a : ↥s → A) :
    Continuous (fun y : Y => cylinder hA hp hu η o x y s a) :=
  (read hA hu η o x).continuous.comp
    (((layout F s hp hu).product η hA hu).cont.comp
      (continuous_pi fun i => continuous_apply (a (s.equivFin.symm i))))

theorem observation_eq (U : X → Y) (x : X) (t : Letter.Pattern A) :
    observation hA hp hu η o U t x = cylinder hA hp hu η o x (U x) t.1 t.2 := rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel m A} {V : Reader A}
    {M : SpinTest 2 → ℝ} {p : Seminorm ℝ (SpinTest 2)} {μ : FieldLaw 2}
    {Ω : ℕ → Type} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)] {T : ∀ n, Tilt (Ω n)}

theorem finite (L : Tilt.Calibration T p M) (ht : Translation (line M))
    (hg : Reference.Generates (line M) μ) (hr : Meet.Restart.Regular V)
    {f : Y → Y} {w v : Y} (hv : Tendsto (fun n => f^[n] w) atTop (𝓝 v))
    (x : X) (k : ℕ) (h₀ : K.advance^[k] (V.initial μ) = cylinder hA hp hu η o x w)
    (he : ∀ n, K.advance (cylinder hA hp hu η o x (f^[n] w)) =
      cylinder hA hp hu η o x (f^[n+1] w)) :
    Letter.Stationary.FiniteAt K V M (cylinder hA hp hu η o x v) :=
  .of_orbit L ht hg hr hv _ (fun s a => (continuous_cylinder hA hp hu η o x s a).continuousAt)
    k h₀ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
