module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Translation of a separated insertion moves the time increment
from the insertion to all the magnetic probe points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation Filter
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

theorem divergence_advance {F : Entries}
    (h : ∀ i j, Sphere.Translates (fun n l y x => F n l y i j x))
    (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 ≤ s) (p : Probe) :
    divergence F (t+s) p = divergence F t (p.later s hs) := by
  let x := axisPoint (-(t+s))
  let y := axisPoint (-t)
  let a := s • Rotation.axis 0
  let p' := p.later s hs
  have hxy : x + a = y := by
    funext k
    change (Pi.single (0 : Fin 3) (-(t+s)) : Point 2) k +
      s * (Pi.single (0 : Fin 3) (1 : ℝ) : Point 2) k =
        (Pi.single (0 : Fin 3) (-t) : Point 2) k
    by_cases hk : k = 0
    · subst k
      simp only [Pi.single_eq_same, mul_one]
      ring
    · simp [hk]
  have hcont : Continuous fun z => (Fin.cons z p.position : Config 2 (p.n+1)) :=
    continuous_id.finCons (A := fun _ : Fin (p.n+1) => Point 2) continuous_const
  have hnear : ∀ᶠ z in 𝓝 x, Function.Injective (Fin.cons z p.position) :=
    ((Stress.Fixed.Construction.isOpen_injective_config _).preimage hcont).eventually_mem
      (p.separated (add_pos_of_pos_of_nonneg ht hs))
  have hd (i : Fin 3) : fderiv ℝ (F p.n p.label p.position i 0) x =
      fderiv ℝ (F p'.n p'.label p'.position i 0) y := by
    have heq : F p.n p.label p.position i 0 =ᶠ[𝓝 x]
        fun z => F p'.n p'.label p'.position i 0 (z+a) :=
      hnear.mono fun z hz => (h i 0 p.label p.position z hz a).symm
    rw [heq.fderiv_eq, fderiv_comp_add_right, hxy]
  change ((-(∑ i, fderiv ℝ (F p.n p.label p.position i 0) x (Rotation.axis i)) : ℝ) : ℂ) =
    ((-(∑ i, fderiv ℝ (F p'.n p'.label p'.position i 0) y (Rotation.axis i)) : ℝ) : ℂ)
  simp only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
