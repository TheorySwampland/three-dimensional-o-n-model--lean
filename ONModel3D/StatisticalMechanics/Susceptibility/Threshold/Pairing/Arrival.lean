module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Product
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Reflection
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Arrival

/-! Apply the two successive odd estimates to the actual dyadic readings.
Their high moments start at twice the magnetic spacing. The terminal
wall ratio is fixed before either of the inside limits is taken. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant PhaseDiagram Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Detect (Row)
open Synchronous (Reading)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {β ρ c : ℝ} {s n k : ℕ → ℕ} {X : ℕ → Reading} {A : ℕ → ℝ}
    {o : Bool} {d : Fin 3} {J : ℕ}
local notation "ν" => XY.freeState β

theorem inner_far (hh : Orbit.Inside (dyadic ν s X) n ((2:ℝ)^ρ) k A)
    (hJ : 1 ≤ J) (j : ℕ) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, j*spacing s n k q ≤ mesh s n q.2/J := by
  have hk := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp hh.cofinal
  refine eventually_curry_iff.mpr ?_
  filter_upwards [hk.eventually_ge_atTop (j*J)] with t ht
  filter_upwards [hh.history t] with i hi
  rw [Nat.le_div_iff_mul_le hJ, ← mesh_inner s hi.1, ← twice_spacing s n k (t,i),
    mul_right_comm]
  exact Nat.mul_le_mul ht (Nat.le_mul_of_pos_left _ (by decide))

private theorem inner_signed (hsym : ∀ᶠ i in atTop, Unit.Scalar (X i) ∧
    ∀ σ, X i (σ ∘ axisReflection d 0) = X i σ) (n s k : ℕ → ℕ) (c : ℝ) (a : Fin 2) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, Signed o d (innerArm ν s n X k d o c a q) := by
  refine eventually_curry_iff.mpr (.of_forall fun j => ?_)
  filter_upwards [hsym] with i hi
  refine signed _ _ _ ?_ ?_
  · intro σ τ h
    let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
    have he : τ = Critical.rotate U.symm σ := funext fun x => Subtype.ext (h x)
    simp only [insertion,normalized,ContinuousMap.smul_apply,he,hi.1 U σ]
  · intro _ σ
    simp only [insertion,normalized,ContinuousMap.smul_apply,hi.2 σ]

private theorem inner_support (hn : Tendsto n atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (k : ℕ → ℕ) (c : ℝ) (a : Fin 2) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop,
      DependsOn (innerArm ν s n X k d o c a q) (box (2*spacing s n k q) : Set Site) := by
  have he : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, DependsOn (X q.2) (box (s q.2) : Set Site) :=
    eventually_curry_iff.mpr (.of_forall fun _ => hx)
  filter_upwards [he,spacing_small s k hn] with q hq hr
  exact arm_depends _ _ _ (normalized_depends
    (hq.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))) (by omega)

theorem arrive [NonGaussian.IsBoundaryPhase β] (hμ : Row β ν) (ha : AxialPower β)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (hs : Tendsto s atTop atTop) (hn : Tendsto n atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hi : Initial β s X) (hh : Orbit.Inside (dyadic ν s X) n ((2:ℝ)^ρ) k A)
    (hw : WallPower β ν o)
    (hsym : ∀ᶠ i in atTop, Unit.Scalar (X i) ∧ ∀ σ, X i (σ ∘ axisReflection d 0) = X i σ)
    (ht : ∀ a : Fin 2, Tendsto (fun q : ℕ × ℕ × ℕ =>
      D ν (innerArm ν s n X k d o c a q.2) ((q.1*spacing s n k q.2 : ℕ):ℝ) /
        Direction.weight ν o (spacing s n k q.2) (q.1*spacing s n k q.2))
      (atTop.curry (atTop.curry atTop)) (𝓝 0)) :
    Inner β s n X k d o c := by
  filter_upwards [eventually_ge_atTop 1] with J hJ p hp a
  exact hw.vector hμ ha (by omega : 128 ≤ 2*p) (by omega : 0 < p) le_rfl
    (by decide : 0 < 2) (spacing_top hs n k) (inner_far hh hJ)
    (inner_signed hsym n s k c a) (inner_support hn hx k c a)
    (inner_high hμ ha hρ hρ' hs hn hx hi hh c d o a (by omega)) (ht a)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
