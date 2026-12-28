module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Entropy
public import ONModel3D.StatisticalMechanics.Cylinder.High.Comparison
import Mathlib.Tactic

/-! Two continuous readout identities for opposite layers determine the masses of both
one-layer tests and the Hilbert–Schmidt norm of the half-period kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open LeeYang (mean prior partition)
open Stiffness
open Stiffness.Markov (outer spins moment continuous_outer continuous_spins bridge cost load off rest vectors)
open LayerBridge.Capacity (splice)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {S A B U : Finset V} {x y : V} {D M : ℝ}

open FixedCenter.Large.Cylinder

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {r : ℕ}

def Base (μ : Measure Y) (p : (V → Spin N) → Y × Y) : Prop :=
  ∀ F : Y × Y → ℝ, Continuous F →
    (∫ σ, F (p σ) ∂prior V N) = ∫ x, ∫ y, F (x,y) ∂μ ∂μ

def Test (J : V → V → ℝ) (H : V → SpinSpace N) (μ : Measure Y)
    (p : (V → Spin N) → Y × Y) (K : C(Y × Y, ℝ)) : Prop :=
  ∀ F : Y × Y → ℝ, Continuous F →
    (∫ σ, F (p σ) * Real.exp (spins J H σ) ∂prior V N) =
      ∫ x, ∫ y, F (x,y) * K (x,y)^2 ∂μ ∂μ

variable {p : (V → Spin N) → Y × Y}

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  [IsProbabilityMeasure μ] [DecidableEq V] in
theorem Test.square_eq (ht : Test J H μ p K) :
    square μ K = partition (spins J H) := by
  simpa only [square, Real.norm_eq_abs, sq_abs, one_mul, LeeYang.partition] using
    (ht (fun _ => 1) continuous_const).symm

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  [IsProbabilityMeasure μ] [DecidableEq V] in
theorem Test.norm_eq (ht : Test J H μ p K) (hb : Base μ p) :
    (∫ σ, K (p σ)^2 ∂prior V N) = partition (spins J H) := by
  rw [hb _ (K.continuous.fun_pow 2), ← ht.square_eq]
  simp only [square, Real.norm_eq_abs, sq_abs]

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] in
theorem Base.left (hb : Base μ p) (hJ : ∀ x y, J x y = J y x) (f : C(Y, ℝ))
    (hf : ∀ σ, f (p σ).1 = root J H A σ) :
    mass μ f = partition (spins J H) := by
  have he := hb (fun z => f z.1 ^ 2) ((f.continuous.comp continuous_fst).pow 2)
  simp only [hf, root_square, outer_integral hJ, integral_const, probReal_univ, one_smul] at he
  simpa only [mass, Real.norm_eq_abs, sq_abs] using he.symm

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] in
theorem Base.right (hb : Base μ p) (hJ : ∀ x y, J x y = J y x) (g : C(Y, ℝ))
    (hg : ∀ σ, g (p σ).2 = root J H B σ) :
    mass μ g = partition (spins J H) := by
  have he := hb (fun z => g z.2 ^ 2) ((g.continuous.comp continuous_snd).pow 2)
  simp only [hg, root_square, outer_integral hJ, integral_const, probReal_univ, one_smul] at he
  simpa only [mass, Real.norm_eq_abs, sq_abs] using he.symm

theorem Test.value_eq (ht : Test J H μ p K) (hp : ∀ z, 0 < K z)
    (f g : C(Y, ℝ)) (hf : ∀ σ, f (p σ).1 = root J H A σ)
    (hg : ∀ σ, g (p σ).2 = root J H B σ) :
    mean (spins J H) (fun σ => root J H A σ * root J H B σ / K (p σ)) =
      value μ K f g / partition (spins J H) := by
  let F (z : Y × Y) := f z.1 * g z.2 / K z
  have hc : Continuous F := ((f.continuous.comp continuous_fst).mul
    (g.continuous.comp continuous_snd)).div₀ K.continuous fun z => (hp z).ne'
  rw [LeeYang.mean]
  refine congrArg (· / _) (Eq.trans ?_ ((ht F hc).trans ?_))
  · simp only [F, hf, hg]
  rw [value]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [act_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [F]
  have := hp (x,y)
  field_simp

theorem Test.bound (ht : Test J H μ p K) (hb : Base μ p)
    (hJ : ∀ x y, J x y = J y x) (hp : ∀ z, 0 < K z) (hK : Hermitian K)
    (hc : Continuous p) (hd : ∀ η σ, p (splice (A ∪ B) η σ) = p σ)
    (f g : C(Y, ℝ)) (hf : ∀ σ, f (p σ).1 = root J H A σ)
    (hg : ∀ σ, g (p σ).2 = root J H B σ) (hr : 0 < r) :
    |Real.log (square μ (power μ K (r-1))) - r * Real.log (partition (spins J H))| ≤
      (r:ℝ) * information J H A B := by
  have ha := affinity (u := fun σ => K (p σ)) hJ (K.continuous.comp hc)
    (fun σ => hp _) (fun η σ => congrArg K (hd η σ)) (ht.norm_eq hb)
  rw [ht.value_eq hp f g hf hg] at ha
  exact log_comparison (LeeYang.partition_pos (continuous_spins J H)) hK f g
    (hb.left hJ f hf) (hb.right hJ g hg) ha ht.square_eq hr

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
