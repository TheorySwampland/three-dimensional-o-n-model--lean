module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

/-! A bound on every repeated-window moment using only the opposite-sign
pairing. The two shrinking supports can have unrelated diameters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {x y : Point 2} {f g : RealTest}

theorem Concentrates.eventually_bump {f : ℕ → RealTest} (hf : Concentrates f x)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ j in atTop, IsUnitBumpAt (f j) x r := by
  filter_upwards [hf.eventually_near hr] with j hj
  exact ⟨(hf.1 j).2.1,(hf.1 j).2.2,fun u hu => Metric.mem_closedBall.mpr (hj u hu).le⟩

theorem Input.repeated_nonneg (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g) (k : ℕ) :
    0 ≤ repeated μ k f g :=
  h.moment_nonneg (List.forall_mem_replicate.mpr (.inr hf))
    (List.forall_mem_replicate.mpr (.inr hg))

theorem Input.repeated_le (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g) (k : ℕ) :
    repeated μ k f g ≤ (k.factorial : ℝ) * (moment μ [f] [g]).re ^ k := by
  induction k with
  | zero => simp [repeated,moment]
  | succ k ih =>
    have hp : 0 ≤ (moment μ [f] [g]).re := h.repeated_nonneg hf hg 1
    refine (h.replicate_bound hf hg k).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih hp) (Nat.cast_nonneg _)).trans_eq ?_)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

theorem Input.repeated_bounded (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (hxy : x ≠ y) {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y)
    (k : ℕ) : IsBoundedUnder (· ≤ ·) atTop (fun j => repeated μ k (f j) (g j)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun j => repeated μ k (f j) (g j)) := by
  have ht := (Complex.continuous_re.tendsto _).comp (pair_tendsto_of_concentrates hu hxy hf hg)
  refine ⟨((ht.pow k).const_mul (k.factorial : ℝ)).isBoundedUnder_le.mono_le ?_,
    isBoundedUnder_of_eventually_ge (a := 0) ?_⟩
  · exact Eventually.of_forall fun j => h.repeated_le (hf.window j) (hg.window j) k
  · exact Eventually.of_forall fun j => h.repeated_nonneg (hf.window j) (hg.window j) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
