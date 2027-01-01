module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Sample

/-! Splitting a single target into smooth probes preserves the
transfer equation, the total charge and reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Reference.Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

open Critical
open Reference.Observation (Grid)
variable {n : ℕ} {I : Type}
    {p : Seminorm ℝ (SpinTest 2)} {t : Fin n → Fin n → ℝ} {H K u : ℝ}

open Letter.Packet.Field.Plane (mirrorTest)
open Locality (Transport)

open Atlas (Resolution Instrument)
variable {s : Resolution} {N : ℕ} {τ : ℝ}

structure Localized (D : Chain ℝ V E) (J : E 0 →L[ℝ] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ) (ρ C δ : ℝ)
    (I : Type) (p : Seminorm ℝ (SpinTest 2)) (s : Resolution) (N : ℕ) (τ H K : ℝ) where
  odd : Odd D J L ρ C δ
  Y : SpinTest 2 →L[ℝ] (∀ i, V i)
  A : Fin (s.count N) → I → E 0 →L[ℝ] ℝ
  transfer : ∀ f (i : Fin m), Y f i.succ = D.A i (Y f i.castSucc)
  total : ∀ f, p f ≤ 1 → ‖Y f‖ ≤ K
  charge : ∀ i a, ‖A i a‖ ≤ H
  window : ∀ j, ∃ P Q, Spatial D J L ρ C δ P Q ∧
    (∀ f, p f ≤ 1 → ‖fun l => P l (Y (s.cut N j f) l)‖ ≤ K) ∧
    ∀ i a x, A i a (Q 0 x) = exp (shift s τ N i j) • A i a x
  mirror : Transport D D
  input : ∀ b, mirror.field 0 (J b) = J (mirror.low 0 b)
  layer : ∀ (j : Fin m) v, mirror.field j.succ (L j v) = L j (mirror.field j.castSucc v)
  target : ∀ f, mirror.apply (Y f) = Y (mirrorTest f)
  read : ∀ i a b, A (s.pair N i) a (mirror.low 0 b) = A i a b

namespace Localized

variable (z : Localized D J L ρ C δ I p s N τ H K)

def split : Location D J L ρ C δ I p (shift s τ N) H K where
  odd := z.odd
  Y j := z.Y.comp (s.cut N j)
  A := z.A
  transfer _ _ := z.transfer _
  total f hf := by
    simp only [ContinuousLinearMap.comp_apply,← map_sum,s.cut_total]
    exact z.total f hf
  charge := z.charge
  window := z.window

omit [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)] in
theorem total_eq (f : SpinTest 2) : ∑ j, z.split.Y j f = z.Y f := by
  change ∑ j, z.Y (s.cut N j f) = _
  rw [← map_sum,s.cut_total]

omit [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)] in
theorem mirrored : z.split.Mirrored (s.pair N) z.mirror := by
  refine ⟨z.input,z.layer,?_,z.read⟩
  intro j f
  change z.mirror.apply (z.Y (s.cut N j f.val)) = z.Y (s.cut N (s.pair N j) (mirrorTest f.val))
  rw [z.target,s.cut_mirror]

end Localized

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
