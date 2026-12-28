module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

/-! The last cutoff can fall between two consecutive powers of two.
This gives a uniform summable bound for that last difference as well. -/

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

def UniformDecay (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (μ : FieldLaw 2) : Prop :=
  ∃ D q : ℝ, 0 ≤ D ∧ 0 < q ∧ ∀ (a : Spacing) (x : Point 2) {L M : ℝ},
    1 ≤ L → ∀ hle : L ≤ M, M ≤ 2*L →
      Agreement W H k hk hle Δ a x μ (D * Real.exp (-3 * (q * M)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {ψ : RealTest}

theorem UniformDecay.decay (hd : UniformDecay W H k hk Δ μ) : Decay W H k hk Δ μ := by
  obtain ⟨D,q,hD,hq,ht⟩ := hd
  exact ⟨D,q,hD,hq,fun a x n => ht a x (one_le_pow₀ one_le_two) _
    (by rw [pow_succ'])⟩

theorem UniformDecay.tail (hd : UniformDecay W H k hk Δ μ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hψ : HasCompactSupport ⇑ψ) :
    ∃ p : ℕ → ℝ, Summable p ∧ (∀ n, 0 ≤ p n) ∧
      ∀ (a : Spacing) (x : Point 2) (n : ℕ) (j : Fin 3) (M : ℝ),
        2^n ≤ M → M ≤ 2^(n+1) →
        (203*a.val*2^(n+1))^(3-j.val) *
          ‖Sensor.measurement W H k hk M Δ a x μ ψ j -
            Sensor.measurement W H k hk (2^n) Δ a x μ ψ j‖ ≤ p n := by
  obtain ⟨D,q,hD,hq,ht⟩ := hd
  obtain ⟨C,F,hs⟩ := Taylor.smooth hψ
  let B := Sensor.bound W k μ
  let v (j : Fin 3) :=
    amplitude k (Signal.rate B) (max 2 B) D (Taylor.coefficient C F j)
  obtain ⟨T,hT⟩ := Finite.exists_le v
  have hq' := half_pos hq
  let p := ray (203^3*|T|) (q/2)
  refine ⟨fun n => p (n+1), (ray_summable _ hq').comp_injective
    (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective),
    fun n => ray_nonneg (by positivity) _ _,?_⟩
  intro a x n j M hm hu
  have hp : 0 < a.val := a.property
  have hl : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have hM := hl.trans hm
  apply ray_le hp (abs_nonneg T) ((hT j).trans (le_abs_self _))
  have he := (ht a x hl hm (by rwa [← pow_succ'])).step hl hD (regular hν hS h)
    h.reconstruction h.dilation hs j
  have hv : 0 ≤ v j := by unfold v amplitude; positivity
  change _ ≤ v j * _ * _ * _ * _ at he
  refine he.trans ?_
  have hqM : -(q*M) ≤ -(q/2)*2^(n+1) := by
    rw [pow_succ']
    linarith only [mul_le_mul_of_nonneg_left hm hq.le]
  gcongr

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
