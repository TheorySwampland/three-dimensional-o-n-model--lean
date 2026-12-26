module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Contact
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Recovery of the transport map and its inverse from the two contact gradients.
The scalar inverse is smooth at every value actually taken by the velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Potential

variable {c : ℝ → ℝ}

/-- Invert the cost derivative on its image, with a measurable extension outside. -/
def Smooth.inv (hc : Smooth c) : ℝ → ℝ :=
  (hc.continuous_deriv.measurableEmbedding hc.strictMono_deriv.injective).invFun

theorem Smooth.measurable_inv (hc : Smooth c) : Measurable hc.inv :=
  (hc.continuous_deriv.measurableEmbedding hc.strictMono_deriv.injective).measurable_invFun

@[simp]
theorem Smooth.inv_deriv (hc : Smooth c) (t : ℝ) : hc.inv (deriv c t) = t :=
  (hc.continuous_deriv.measurableEmbedding hc.strictMono_deriv.injective).leftInverse_invFun t

theorem Smooth.hasStrictDerivAt_inv (hc : Smooth c) (t : ℝ) :
    HasStrictDerivAt hc.inv (deriv (deriv c) t)⁻¹ (deriv c t) := by
  have h := (ContDiff.deriv' (n := 1) hc.contDiff).hasStrictDerivAt (x := t) (by decide)
  exact h.to_local_left_inverse (hc.pos t).ne' (Filter.Eventually.of_forall hc.inv_deriv)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}
  {φ ψ p q : (ι → ℝ) → ℝ} {x y a d : ι → ℝ} {μ ν : Measure (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)

/-- The target as a measurable function of the source. -/
def Smooth.forward (hc : Smooth c) (φ : E → ℝ) (x : E) : E :=
  fun i => x i - hc.inv (fderiv ℝ φ x (Pi.single i 1))

/-- The source as a measurable function of the target. -/
def Smooth.backward (hc : Smooth c) (ψ : E → ℝ) (y : E) : E :=
  fun i => y i + hc.inv (-fderiv ℝ ψ y (Pi.single i 1))

theorem Smooth.measurable_forward (hc : Smooth c) (φ : E → ℝ) : Measurable (hc.forward φ) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).sub
    (hc.measurable_inv.comp (measurable_fderiv_apply_const ℝ φ (Pi.single i 1)))

theorem Smooth.measurable_backward (hc : Smooth c) (ψ : E → ℝ) : Measurable (hc.backward ψ) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add
    (hc.measurable_inv.comp (measurable_fderiv_apply_const ℝ ψ (Pi.single i 1)).neg)

theorem Dual.forward_eq (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    (hx : x ∈ interior K) (hy : y ∈ K) (he : φ x + ψ y = cost c (x, y))
    (hφ : DifferentiableAt ℝ φ x) : hc.forward φ x = y := by
  ext i
  simp [Smooth.forward, h.fderiv_left hc hx hy he hφ, dotProduct_single, speed]

theorem Dual.backward_eq (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    (hx : x ∈ K) (hy : y ∈ interior K) (he : φ x + ψ y = cost c (x, y))
    (hψ : DifferentiableAt ℝ ψ y) : hc.backward ψ y = x := by
  ext i
  simp [Smooth.backward, h.fderiv_right hc hx hy he hψ, dotProduct_single, speed]

theorem Dual.forward_eq_of_mem (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {z : E × E} (hz : z ∈ graph K c φ ψ) : hc.forward φ z.1 = z.2 :=
  h.forward_eq hc hz.1 (interior_subset hz.2.1) hz.2.2.1 hz.2.2.2.1

theorem Dual.backward_eq_of_mem (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {z : E × E} (hz : z ∈ graph K c φ ψ) : hc.backward ψ z.2 = z.1 :=
  h.backward_eq hc (interior_subset hz.1) hz.2.1 hz.2.2.1 hz.2.2.2.2

theorem Dual.map_forward (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c)
    (hπ : IsPlan μ ν π) (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    μ.map (fun x => (x, hc.forward φ x)) = π := by
  erw [← hπ.fst, Measure.map_map (measurable_id.prodMk (hc.measurable_forward φ)) measurable_fst]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h.ae_graph hπ hp hq] with z hz
  exact Prod.ext rfl (h.forward_eq_of_mem hc hz)

theorem Dual.map_backward (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c)
    (hπ : IsPlan μ ν π) (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    ν.map (fun y => (hc.backward ψ y, y)) = π := by
  erw [← hπ.snd, Measure.map_map ((hc.measurable_backward ψ).prodMk measurable_id) measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h.ae_graph hπ hp hq] with z hz
  exact Prod.ext (h.backward_eq_of_mem hc hz) rfl

omit [DecidableEq ι] in
theorem Dual.injOn_fst (h : Dual K (cost c) π φ ψ) (hc : Smooth c) :
    InjOn Prod.fst (graph K c φ ψ) := by
  classical
  intro z hz z' hz' e
  exact Prod.ext e ((h.forward_eq_of_mem hc hz).symm.trans
    ((congrArg (hc.forward φ) e).trans (h.forward_eq_of_mem hc hz')))

omit [DecidableEq ι] in
theorem Dual.injOn_snd (h : Dual K (cost c) π φ ψ) (hc : Smooth c) :
    InjOn Prod.snd (graph K c φ ψ) := by
  classical
  intro z hz z' hz' e
  exact Prod.ext ((h.backward_eq_of_mem hc hz).symm.trans
    ((congrArg (hc.backward ψ) e).trans (h.backward_eq_of_mem hc hz'))) e

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
