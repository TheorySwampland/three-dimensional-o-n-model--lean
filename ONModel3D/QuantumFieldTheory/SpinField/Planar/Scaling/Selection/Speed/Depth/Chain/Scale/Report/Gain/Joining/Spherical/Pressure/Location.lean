module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read each localized target through the very same controller as
its sum. Only the directional estimate uses the reweighted chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

open Critical
open Reference.Observation (Grid)
variable {n : ℕ} {I : Type}
    {p : Seminorm ℝ (SpinTest 2)} {t : Fin n → Fin n → ℝ} {H K u : ℝ}

structure Location (D : Chain ℝ V E) (J : E 0 →L[ℝ] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ) (ρ C δ : ℝ) (I : Type)
    (p : Seminorm ℝ (SpinTest 2)) (t : Fin n → Fin n → ℝ) (H K : ℝ) where
  odd : Odd D J L ρ C δ
  Y : Fin n → SpinTest 2 →L[ℝ] (∀ i, V i)
  A : Fin n → I → E 0 →L[ℝ] ℝ
  transfer : ∀ j f (i : Fin m), Y j f i.succ = D.A i (Y j f i.castSucc)
  total : ∀ f, p f ≤ 1 → ‖∑ j, Y j f‖ ≤ K
  charge : ∀ i a, ‖A i a‖ ≤ H
  window : ∀ j, ∃ P Q, Spatial D J L ρ C δ P Q ∧
    (∀ f, p f ≤ 1 → ‖fun l => P l (Y j f l)‖ ≤ K) ∧
    ∀ i a x, A i a (Q 0 x) = exp (t i j) • A i a x

namespace Location

variable (q : Location D J L ρ C δ I p t H K) (c : Controller D J L ρ C δ)

def input (u : ℝ) (f : SpinTest 2) := u • c.b (∑ j, q.Y j f)

def link (u : ℝ) (i j : Fin n) (a : I) : Field 2 :=
  u • (q.A i a).comp (c.b.comp (q.Y j))

theorem split (i : Fin n) (a : I) (u : ℝ) (f : SpinTest 2) :
    (∑ j, q.link c u i j a) f = q.A i a (q.input c u f) := by
  rw [input,map_smul,map_sum,map_sum,sum_apply,smul_sum]
  rfl

theorem input_bound (hu : 0 ≤ u) {f : SpinTest 2} (hf : p f ≤ 1) :
    ‖q.input c u f‖ ≤ u * (Response.price C δ * K) := by
  rw [input,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left ((c.b.le_of_opNorm_le c.bound _).trans
    (mul_le_mul_of_nonneg_left (q.total f hf) q.odd.price)) hu

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

theorem decay (hu : 0 ≤ u) {f : SpinTest 2} (hf : p f ≤ 1) (i j : Fin n) (a : I) :
    |q.link c u i j a f| ≤ u * (H * (Response.price C δ * K) * exp (-t i j)) := by
  obtain ⟨P,Q,h,hp,hq⟩ := q.window j
  have hz := Locality.decay P Q h.stable q.odd.nonneg q.odd.small h.input h.step
    (q.transfer j f) (c.solution _ (q.transfer j f)) (q.A i a) (q.charge i a)
    (hp f hf) (hq i a)
  change |u * q.A i a (c.b (q.Y j f))| ≤ _
  rw [abs_mul,abs_of_nonneg hu,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hz hu

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
