module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Ray

/-! Uniform summability of the ordinary detector costs, given exponential
decay for the long tuples and for the change in the short tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem cost (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {ψ : RealTest}
    (hψ : HasCompactSupport ⇑ψ) (hd : Decay W H k hk Δ μ) :
    ∃ p : ℕ → ℝ, Summable p ∧ (∀ n, 0 ≤ p n) ∧
      ∀ (a : Spacing) (x : Point 2) (n : ℕ) (j : Fin 3),
        (203*a.val*2^n)^(3-j.val) * ‖Sensor.increment W H k hk Δ a x μ ψ n j‖ ≤ p n := by
  obtain ⟨D,q,hD,hq,ha⟩ := hd
  obtain ⟨A,hA,hb⟩ := initial hν hS h W H k hk ψ hψ
  obtain ⟨C,F,hs⟩ := Taylor.smooth hψ
  let B := Sensor.bound W k μ
  let v (j : Fin 3) :=
    amplitude k (Signal.rate B) (max 2 B) D (Taylor.coefficient C F j)
  obtain ⟨T,hT⟩ := Finite.exists_le v
  let L := A * Real.exp q + |T|
  have hL : 0 ≤ L := add_nonneg (by positivity) (abs_nonneg _)
  refine ⟨ray (203^3*L) q,ray_summable _ hq,ray_nonneg (by positivity) q,?_⟩
  intro a x n j
  have hp : 0 < a.val := a.property
  cases n with
  | zero =>
    apply ray_le hp hL (le_add_of_nonneg_right (abs_nonneg T) : A * Real.exp q ≤ L)
    refine (hb a x ψ ψ 0 j).2.2.trans_eq ?_
    simp only [pow_zero,one_pow,mul_one,Real.exp_neg]
    field_simp
  | succ n =>
    apply ray_le hp hL ((hT j).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (by positivity) : |T| ≤ L)))
    simp only [Sensor.increment,neg_mul]
    exact (ha a x n).step (one_le_pow₀ one_le_two) hD
      (regular hν hS h) h.reconstruction h.dilation hs j

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
