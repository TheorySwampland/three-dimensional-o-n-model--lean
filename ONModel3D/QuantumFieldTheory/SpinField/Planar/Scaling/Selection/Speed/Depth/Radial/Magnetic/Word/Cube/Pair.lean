module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Single

/-! The same free second moment controls the measured forecast
once the point norm and the one-leg error are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

open Meet.Marker (Second word mix rest)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Ω → SpinConfiguration 2} {B η : ℝ}

variable {r : ℕ} {U V : Observable}

theorem Good.enlarge (h : Good r U B) (hp : 0 ≤ B) (ha : B ≤ A) :
    Good r U A := ⟨h.1,h.2.1,h.2.2.trans (pow_le_pow_left₀ hp ha _)⟩

theorem Good.change (h : Good r V B) (hf : Good r (U-V) η)
    (hp : 0 ≤ η) (ha : η ≤ B) :
    Good r U (2*B) := by
  have hc : Continuous U := by simpa using hf.1.add h.1
  have hd : DependsOn U (box r : Set Site) := by
    intro σ τ hσ
    have hv := h.2.1 hσ
    have hu := hf.2.1 hσ
    simp only [Pi.sub_apply,hv,sub_left_inj] at hu
    exact hu
  refine ⟨hc,hd,?_⟩
  let ρ := (freeCube r).toMeasure
  have he := (hf.enlarge hp ha).2.2
  have hi (F : Observable) (hh : Continuous F) : Integrable (fun σ => F σ ^ 2) ρ :=
    (hh.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : ∀ σ, U σ ^ 2 ≤ 2 * ((U-V) σ ^ 2 + V σ ^ 2) := by
    intro σ
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (U σ - 2*V σ)]
  refine (integral_mono (hi U hc) (((hi _ hf.1).add (hi _ h.1)).const_mul 2) hh).trans ?_
  rw [integral_const_mul,integral_add' (hi _ hf.1) (hi _ h.1)]
  have hu := add_le_add he h.2.2
  exact (mul_le_mul_of_nonneg_left hu zero_le_two).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
