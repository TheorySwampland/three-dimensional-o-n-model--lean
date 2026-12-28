module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Local

/-!
# The exact Ward identity at positive spectator width

Both magnetic legs replacing the passive tensor see unit cutoff.
Magnetic covariance on the entire word lets us move their charge
to the other spectators before estimating any derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open scoped Topology ContDiff

namespace StressAction

variable {n : ℕ}

open Insertion.Radial (Index coefficient dir)
open Fixed.Shell.Visitor (labels)

variable {K : Kernel 2} {Δ B t : ℝ} {y : Config 2 (n+1)}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

open Single (LocalLaw localCharge)
open Shear.Single (ordered)

def pairCharge (K : Kernel 2) (Δ B t : ℝ) (A : Tensor) (l : Fin n → Fin 2)
    (y : Config 2 (n+1)) (V : Point 2 → Point 2) (g : Point 2 → ℝ) : ℝ :=
  ∑ i : Index, coefficient Δ B t A i *
    localCharge (ordered K Δ B) (labels l i) (pairPoints t y i) V g

def twin (n : ℕ) : Fin (n+2) → ℝ := Fin.cons 1 (Fin.cons 1 0)

theorem pair_distinct (hy : Function.Injective y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, Function.Injective (pairPoints t y i) := by
  have hi : Function.Injective (Fin.cons (y 0) (Fin.tail y)) := by
    rwa [Fin.cons_self_tail]
  filter_upwards [Splitting.eventually_injective hi] with t ht
  exact fun i => ht i.1 i.2.1

theorem pair_captured (h₀ : g =ᶠ[𝓝 (y 0)] fun _ => 1)
    (he : ∀ j : Fin n, g =ᶠ[𝓝 (y j.succ)] fun _ => 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j,
      g =ᶠ[𝓝 (pairPoints t y i j)] fun _ => twin n j := by
  refine eventually_all.mpr fun i => ?_
  have hs : Tendsto (fun t : ℝ => t • dir i) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using hz.smul_const (dir i)
  have hp := (tendsto_const_nhds (x := y 0)).add hs
  have hm := (tendsto_const_nhds (x := y 0)).sub hs
  rw [add_zero] at hp
  rw [sub_zero] at hm
  filter_upwards [hp.eventually h₀.eventuallyEq_nhds, hm.eventually h₀.eventuallyEq_nhds]
    with t hp' hm' j
  cases j using Fin.cases with
  | zero => simpa only [pairPoints, Multiple.pair, Fin.cons_zero, twin] using hp'
  | succ j =>
    cases j using Fin.cases with
    | zero => simpa only [pairPoints, Multiple.pair, Fin.cons_succ, Fin.cons_zero, twin] using hm'
    | succ j => simpa only [points_succ, twin, Fin.cons_succ, Pi.zero_apply] using he j

theorem charge_on_pair (hl : LocalLaw (ordered K Δ B) K Δ) (hm : MagneticIdentity K Δ)
    (l : Fin n → Fin 2) (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : Index) (hi : Function.Injective (pairPoints t y i))
    (he : ∀ j, g =ᶠ[𝓝 (pairPoints t y i j)] fun _ => twin n j) :
    localCharge (ordered K Δ B) (labels l i) (pairPoints t y i) V g +
      (∑ j : Fin n, localAction Δ (K (n+2) (labels l i)) (pairPoints t y i)
        V j.succ.succ) = 0 := by
  rw [hl _ hi hV hk hg hc he]
  simpa only [Fin.sum_univ_succ, twin, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, one_mul, add_assoc] using
      (hm (labels l i) hi hV hk)

theorem finite_charge (hl : LocalLaw (ordered K Δ B) K Δ) (hm : MagneticIdentity K Δ)
    (A : Tensor) (l : Fin n → Fin 2) (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hi : ∀ i, Function.Injective (pairPoints t y i))
    (hd : ∀ i, DifferentiableAt ℝ (K (n+2) (labels l i)) (pairPoints t y i))
    (he : ∀ i j, g =ᶠ[𝓝 (pairPoints t y i j)] fun _ => twin n j) :
    pairCharge K Δ B t A l y V g =
      -(∑ j : Fin n, localAction Δ (pairValue K Δ B t A l) y V j.succ) := by
  simp_rw [pair_action A l hd Δ B V]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← mul_neg]
  exact congrArg (coefficient Δ B t A i * ·)
    (eq_neg_of_add_eq_zero_left (charge_on_pair hl hm l hV hk hg hc i (hi i) (he i)))

end StressAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
