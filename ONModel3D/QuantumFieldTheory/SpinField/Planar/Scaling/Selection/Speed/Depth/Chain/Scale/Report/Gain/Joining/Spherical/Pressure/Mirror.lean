module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Calibration

/-! The reflection permutes the split targets. Uniqueness of
the boundary problem then reflects the readout of one controller. -/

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

namespace Location

variable (q : Location D J L ρ C δ I p t H K) (c : Controller D J L ρ C δ)

structure Mirrored (pair : Fin n → Fin n) (P : Transport D D) : Prop where
  input : ∀ b, P.field 0 (J b) = J (P.low 0 b)
  layer : ∀ (j : Fin m) v, P.field j.succ (L j v) = L j (P.field j.castSucc v)
  target : ∀ j (f : Upper), P.apply (q.Y j f.val) = q.Y (pair j) (mirrorTest f.val)
  read : ∀ i a b, q.A (pair i) a (P.low 0 b) = q.A i a b

theorem reflect {pair : Fin n → Fin n} {P : Transport D D} (h : q.Mirrored pair P)
    (u : ℝ) (i j : Fin n) (a : I) (f : Upper) :
    q.link c u i j a f.val = q.link c u (pair i) (pair j) a (mirrorTest f.val) := by
  have hi := (Locality.mirror P q.odd.stable q.odd.nonneg q.odd.small
    q.odd.input q.odd.step h.input h.layer (q.transfer (pair j) (mirrorTest f.val))
    (c.solution _ (q.transfer j f.val))
    (c.solution _ (q.transfer (pair j) (mirrorTest f.val))) (h.target j f)).1
  change u * q.A i a (c.b (q.Y j f.val)) =
    u * q.A (pair i) a (c.b (q.Y (pair j) (mirrorTest f.val)))
  rw [← hi,h.read]

omit [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)] in
theorem supported (u : ℝ) (i j : Fin n) (a : I) (f : SpinTest 2) (hf : q.Y j f = 0) :
    q.link c u i j a f = 0 := by
  change u * q.A i a (c.b (q.Y j f)) = 0
  rw [hf,map_zero,map_zero,mul_zero]

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
