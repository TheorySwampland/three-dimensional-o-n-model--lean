module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The energy estimate uses the component unit, whereas the axial
profile uses a dot product. Read the two separated slots in both
units along exactly the same family of shrinking windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter Infrared QFTInfra.Foundation
open Critical.Rotation (probes probes_bump)
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {η Δ : ℝ} {M : MomentFamily 2} {K : Kernel 2}

/-- In component units the axis kernel at a scaling endpoint has
coefficient one. Only separated two-point readings are needed. -/
theorem Reheat.Orbit.axis_kernel (h : Reheat.Orbit P G η) (hQ : Q ∈ Infrared.cluster P G)
    (hs : Scales Q Δ) (hm : RepresentsMoments (Q.map (fun ω => Real.sqrt 2 • ω)) M)
    (hk : RepresentsSeparated M K) :
    ∀ t : ℝ, 0 < t → K 2 ![0,0] ![0, Pi.single 0 t] = t^(-2*Δ) := by
  intro t ht
  obtain ⟨s, _, hl⟩ := h.realize hQ
  have hp : ∀ᶠ i in atTop, 0 < (Real.exp ∘ s) i := Eventually.of_forall fun _ => Real.exp_pos _
  let x : Config 2 2 := ![0, Pi.single 0 t]
  have hi : Function.Injective x := Matrix.injective_pair_iff_ne.mpr fun he =>
    ht.ne' (by simpa using congrFun he.symm 0)
  have ha := h.tests.pair_limit hp hl ht Rotation.radius_tendsto
    (f := probes x) (probes_bump x)
  have hb := FirstZero.Ball.word_limit hm hk ![0,0] hi
    (F := probes x) Rotation.radius_tendsto (probes_bump x)
  rw [← h.power hQ hs t ht]
  refine tendsto_nhds_unique hb (ha.congr fun j => ?_)
  rw [FirstZero.Ball.RealWord, mixedMoment_map_smul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [mixedMoment, Fin.prod_univ_two, Collision.pair, windowPair,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
