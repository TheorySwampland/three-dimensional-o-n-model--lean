module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Peripheral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Velocity

/-! The all-moment product is bilinear in the regular space and differentiates coefficientwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def bilinearTimes (hk : K.push q = q) :
    regular hk →ₗ[ℝ] regular hk →ₗ[ℝ] regular hk where
  toFun := multiply
  map_add' f g := LinearMap.ext fun u => by
    change times (f+g) u = times f u + times g u
    rw [times_comm]
    exact (map_add (multiply u) _ _).trans
      (congrArg₂ (· + ·) (times_comm _ _) (times_comm _ _))
  map_smul' c f := LinearMap.ext fun u => by
    change times (c • f) u = c • times f u
    rw [times_comm]
    exact (map_smul (multiply u) _ _).trans (congrArg (c • ·) (times_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Meet Meet.Reading Meet.Reading.Orbit Reference.LocalTest

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {n m : ℕ} {f g : ℝ → regular hk}

theorem Radial.times (hf : Radial n f) (hg : Radial m g) :
    Radial (n+m) (fun t => times (f t) (g t)) :=
  hf.bilinear hg (bilinearTimes hk)

theorem Radial.velocity_times (hf : Radial n f) (hg : Radial m g) (t : ℝ) :
    Center.velocity (fun s => LocalTest.times (f s) (g s)) t =
      LocalTest.times (Center.velocity f t) (g t) +
        LocalTest.times (f t) (Center.velocity g t) :=
  hf.velocity_bilinear hg (bilinearTimes hk) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
