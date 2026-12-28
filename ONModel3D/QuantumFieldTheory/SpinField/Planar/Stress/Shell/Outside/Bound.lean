module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Combination
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar

/-!
# The reflection estimate from the two lattice half-spaces
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Plane (Atom push form)
open Transfer (reflect)

variable {ι : Type} [Fintype ι]

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hk : HasSpinKernelLimit ν z K 4)
    (l : Fin m → Fin 2) (hy : y ∈ domain m)
    {D : ℝ} (hh : ∀ᶠ j in atTop, reflect (Normal.axis 2) ν.toMeasure
      (level (n j)) (far Z z l y j) (far Z z l y j) ≤ D)
    (a : ι → Atom) {u : ℝ}
    (hu : Tendsto (fun j => Gap.pairing ν (combine z (n j) a) (far Z z l y j)) atTop (𝓝 u))
    (Δ : ℝ) :
    u ^ 2 ≤ form (magneticExtension K) Δ (push Δ a) a * D := by
  have hr := (Threshold.reflected hν).1
  refine le_of_tendsto_of_tendsto (hu.pow 2) (((combine_limit hk Δ a).comp hn).mul_const D) ?_
  filter_upwards [hh, hn.eventually (combine_local ν z a), far_local ν Z z l hn hy]
    with j hj hu' hv
  obtain ⟨U, hU, hu, hA⟩ := hu'
  obtain ⟨V, hV, hv, hB⟩ := hv
  have hs := Dipole.Reflection.scalar_sq_le hr (Normal.axis 2) (le_refl (level (n j)))
    hU hu hV hv hA hB
  have hp := Dipole.Reflection.scalar_nonneg hr (Normal.axis 2) (k := level (n j))
    hU (.inl hu) hA
  exact hs.trans (mul_le_mul_of_nonneg_left hj hp)

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
