module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Location
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bound both the uncut and pointwise link sizes. In the bound
for the sum, normalization uses the whole target before taking
absolute values, so the number of source cells never appears. -/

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
variable {n : ℕ} {I : Type} [Fintype I]
    {p : Seminorm ℝ (SpinTest 2)} {t : Fin n → Fin n → ℝ} {H K u : ℝ}

namespace Location

variable (q : Location D J L ρ C δ I p t H K) (c : Controller D J L ρ C δ)
    {B : ℝ} (W : Grid n I)

def coefficient (I : Type) [Fintype I] (B H C δ K : ℝ) :=
  Fintype.card I * (B * (H * (Response.price C δ * K)))

theorem linear (hb : 0 ≤ W.B) (hw : W.B ≤ B) (hu : 0 ≤ u)
    (f : SpinTest 2) (hf : p f ≤ 1) (i : Fin n) :
    W.size (fun a => (∑ j, q.link c u i j a) f) ≤ coefficient I B H C δ K * u := by
  have ht : 0 ≤ K := (norm_nonneg _).trans (q.total f hf)
  by_cases hi : Nonempty I
  · have hh := (norm_nonneg _).trans (q.charge i hi.some)
    have hm := q.odd.price
    refine (W.size_bound hb (r := H * (u * (Response.price C δ * K))) ?_).trans ?_
    · intro a
      rw [q.split,← Real.norm_eq_abs]
      exact ((q.A i a).le_opNorm _).trans (mul_le_mul (q.charge i a)
        (q.input_bound c hu hf) (norm_nonneg _) hh)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
      (by positivity : 0 ≤ H * (u * (Response.price C δ * K)))) (Nat.cast_nonneg _)).trans_eq ?_
    unfold coefficient
    ring
  let _ : IsEmpty I := not_nonempty_iff.mp hi
  simp [Grid.size,coefficient]

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

theorem point (hb : 0 ≤ W.B) (hw : W.B ≤ B) (hu : 0 ≤ u)
    (f : SpinTest 2) (hf : p f ≤ 1) (i j : Fin n) :
    W.size (fun a => q.link c u i j a f) ≤ coefficient I B H C δ K * u * exp (-t i j) := by
  by_cases hi : Nonempty I
  · have hh := (norm_nonneg _).trans (q.charge i hi.some)
    have hm := q.odd.price
    have ht := (norm_nonneg _).trans (q.total f hf)
    refine (W.size_bound hb (q.decay c hu hf i j)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
      (by positivity : 0 ≤ u * (H * (Response.price C δ * K) * exp (-t i j))))
      (Nat.cast_nonneg _)).trans_eq ?_
    unfold coefficient
    ring
  let _ : IsEmpty I := not_nonempty_iff.mp hi
  simp [Grid.size,coefficient]

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
