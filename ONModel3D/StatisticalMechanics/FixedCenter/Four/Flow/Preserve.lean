module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Cutoff
import Mathlib.Tactic

/-! All derivatives used by the discrete integration-by-parts formula
are unchanged on the closed inner box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter Elliptic
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) (q : Base N V E) (s : ℝ) {x : Space E} (hx : Small x)

include hx

omit [DecidableEq V] [DecidableEq E] in
theorem cutPressure_eq : cutPressure G t q s x = pressure G t q s x :=
  (pressure_germ G t q s hx).eq_of_nhds

theorem cutField_eq : cutField G t q s x = backward G t q s x :=
  funext fun j => (field_germ G t q s hx j).eq_of_nhds

omit [DecidableEq V] [DecidableEq E] in
theorem cut_dt : Ito.dt (cutPressure G t q) s x = Ito.dt (pressure G t q) s x := by
  simp only [Ito.dt,cutPressure_eq G t q _ hx]

theorem cut_dt_field (j : Index E) :
    Ito.dt (Ito.component (cutField G t q) j) s x =
      Ito.dt (Ito.component (backward G t q) j) s x := by
  simp only [Ito.dt,Ito.component,cutField_eq G t q _ hx]

omit [DecidableEq V] in
theorem cut_grad (j : Index E) :
    Ito.grad (cutPressure G t q) s x j = Ito.grad (pressure G t q) s x j := by
  rw [Ito.grad, Ito.grad, D, D, (pressure_germ G t q s hx).fderiv_eq]

omit [DecidableEq V] in
theorem cut_hess (j k : Index E) :
    Ito.hess (cutPressure G t q) s x j k = Ito.hess (pressure G t q) s x j k := by
  have he : D j (cutPressure G t q s) =ᶠ[𝓝 x] D j (pressure G t q s) := by
    filter_upwards [(pressure_germ G t q s hx).fderiv (𝕜 := ℝ)] with y hy
    rw [D,D,hy]
  exact congrArg (fun L : Space E →L[ℝ] ℝ => L (Pi.single k 1)) he.fderiv_eq

theorem cut_jac (j k : Index E) :
    Ito.jac (cutField G t q) s x j k = Ito.jac (backward G t q) s x j k := by
  change D k (Ito.component (cutField G t q) j s) x =
    D k (Ito.component (backward G t q) j s) x
  rw [D,D,(field_germ G t q s hx j).fderiv_eq]

theorem cut_drift :
    Ito.drift (cutPressure G t q) (cutField G t q) s x =
      Ito.drift (pressure G t q) (backward G t q) s x := by
  simp only [Ito.drift, Ito.radial, cut_dt G t q s hx, cut_hess G t q s hx,
    cut_jac G t q s hx, cutField_eq G t q s hx]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
