module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Response

/-! A finite or ultrafilter-negligible change of the mesh counts leaves
the reading predicate and hence every selected plane functional unchanged.
This allows a positive count at every index for lattice slit constructions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical Filter
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark fine)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable)
open scoped Topology InnerProductSpace Classical

variable {u : Ultrafilter ℕ} {N M : ℕ → ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem read_of_eq {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H}
    {X : ℕ → Observable} {t : ℝ} {x : H}
    (h : N =ᶠ[(u : Filter ℕ)] M) (hx : Reading C N j X t x) :
    Reading C M j X t x := by
  obtain ⟨z,hz,hr⟩ := hx
  refine ⟨z,hz,fun q hq => hr q (hq.congr' ?_)⟩
  filter_upwards [h] with i hi
  rw [hi]

theorem atPlane_eq (C : Frame P (u : Filter ℕ)) (h : N =ᶠ[(u : Filter ℕ)] M)
    (j : P.E →ₗᵢ[ℝ] H) (t : ℝ) (X : ℕ → Observable) :
    atPlane C N j t X = atPlane C M j t X := by
  let choose (A : H → Prop) : H →L[ℝ] ℝ :=
    if ha : ∃ y, A y then Complex.reCLM.comp ((innerSL ℂ ha.choose).restrictScalars ℝ) else 0
  exact congrArg choose (show Reading C N j X t = Reading C M j X t from
    funext fun _ => propext ⟨read_of_eq h,read_of_eq h.symm⟩)

namespace Experiment

variable {E F : Experiment u P H} {n : ℕ}

structure Equivalent (E F : Experiment u P H) : Prop where
  counts : E.N =ᶠ[(u : Filter ℕ)] F.N
  frame : E.C = F.C
  embedding : E.j = F.j
  tables : E.family = F.family
  exponent : E.Δ = F.Δ
  templates : E.W = F.W

theorem mixed_eq (h : Equivalent E F) (t : ℝ) (η : Fin n → Mark) (z : Config 2 n) :
    E.mixed t η z = F.mixed t η z := by
  unfold mixed
  apply congrArg (weak (fine n))
  funext e
  unfold test
  rw [h.frame,h.embedding,h.tables,h.exponent,h.templates,atPlane_eq _ h.counts]

theorem response_eq (h : Equivalent E F) (t : ℝ) (η : Fin n → Mark) (z : Config 2 n) (x : H) :
    E.response t η z x = F.response t η z x := by
  funext y
  ext i j
  rw [response_apply,response_apply,mixed_eq h]

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
