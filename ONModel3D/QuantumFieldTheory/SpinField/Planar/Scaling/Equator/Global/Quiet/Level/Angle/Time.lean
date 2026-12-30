module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Time
import UniqueCFT.Conformal.Spectrum.Axis

/-! The plane clock has the same positive heat as the Wightman group.
On a joint test it damps the total physical energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Recovery.Plane (space vacuum)
open UniqueCFT.GNS (tailMomentum)
open UniqueCFT.GNS.Spectrum
open UniqueCFT.GNS.Spectrum.Wick (physics PositiveMomenta momenta_time damping totalTail)
open UniqueCFT.Diamond.Domain (UpperBound vertical)
open scoped Topology

variable {m : ℕ}

theorem Momenta.positive {p : Config 2 m} (hp : p ∈ Momenta m) : PositiveMomenta p := by
  intro i
  rw [momenta_time]
  have h : 0 ≤ tailMomentum p i 0 := (hp i).1
  simpa only [tailMomentum,Finset.sum_apply,Finset.sum_filter,Fin.le_iff_val_le_val] using h

theorem Momenta.tail {p : Config 2 (m+1)} (hp : p ∈ Momenta (m+1)) :
    Fin.tail p ∈ Momenta m := by
  intro i
  have he : tailMomentum p i.succ = tailMomentum (Fin.tail p) i := by
    simp [tailMomentum,Finset.sum_filter,Fin.sum_univ_succ,Fin.tail]
  rw [← he]
  exact hp _

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W)
    (T : Traces hm) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (J.vector (w.map Letter.entry)))))

include hI in
/-- The plane embedding intertwines the entire closed upper half plane. -/
theorem clock_continuation {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    C z (I x) = I (continuation (time_positive hr ha hw hW) z x) := by
  have hl : UpperBound (fun z => C z (I x)) ‖I x‖ :=
    ⟨H.orbit _,H.strong _,fun z h => ((C z).le_of_opNorm_le (H.bound h) _).trans_eq (one_mul _)⟩
  have hu := upper (time_positive hr ha hw hW) x
  have hr' : UpperBound (fun z => I (continuation (time_positive hr ha hw hW) z x)) ‖x‖ :=
    ⟨I.toContinuousLinearMap.differentiable.comp_differentiableOn hu.hol,
      I.continuous.comp_continuousOn hu.cont,fun z h => (I.norm_map _).trans_le (hu.bound z h)⟩
  refine hl.unique hr' (fun t => ?_) hz
  simp only [continuation_real]
  exact (MagneticNet.time_intertwines T H I hI hr ha hw hW t x).symm

include hI hW in
/-- A test with the damped kernel gives the heated plane vector. -/
theorem clock_joint (l : Fin m → Fin 2) {s : ℝ} (hs : 0 < s) {φ ψ : Test 2 m}
    (h : ∀ p ∈ Momenta m, physics ψ p = damping s (totalTail p) * physics φ p) :
    C (s*Complex.I) (I (joint hr ha hw l φ)) = I (joint hr ha hw l ψ) := by
  exact (clock_continuation H hr ha hw hW T I hI (z := vertical s) (by simpa using hs.le) _).trans
    (congrArg I (heat_joint hr ha hw hW l hs h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
