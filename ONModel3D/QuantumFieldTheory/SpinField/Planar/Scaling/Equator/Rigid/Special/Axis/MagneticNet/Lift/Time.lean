module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Total
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel

/-! Translating a real time window translates the entire clipped word under the plane clock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open Probe (Clock Letter Traces average_apply average_integrable level_pos)
open Recovery.Plane (space vacuum)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open scoped Topology

private def timeLetter (s : ℝ) (b : Letter) : Letter :=
  { b with point := (b.point.1 + s, b.point.2) }

private theorem timeLetter_temporal (s : ℝ) (b : Letter) (u : ℝ) :
    (timeLetter s b).temporal u = b.temporal (u - s) := by
  simp only [Letter.temporal, timeLetter, sub_add_eq_sub_sub, add_comm b.point.1 s]

private theorem timeLetter_entry (s : ℝ) (b : Letter) :
    Transfer.shiftTest (ofSpaceTime s 0 0) b.entry.2 = (timeLetter s b).entry.2 := by
  have hp : Margin.wedgeCoordinates.symm (ofSpaceTime s 0 0) = Pi.single (0 : Fin 3) s := by
    apply Margin.wedgeCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, Margin.wedgeCoordinates_apply]
    simp [Pi.single_eq_of_ne]
  apply SchwartzMap.ext
  intro x
  rw [Transfer.shiftTest_apply, hp]
  change (b.test (x - Pi.single 0 s) : ℂ) = ((timeLetter s b).test x : ℂ)
  have hy : (Reading.event (x - Pi.single 0 s)).2 = (Reading.event x).2 := by
    rw [Reading.event_apply, Reading.event_apply]
    ext i
    change (x - (Pi.single (0 : Fin 3) s : Point 2)) i.succ = x i.succ
    rw [Pi.sub_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), sub_zero]
  rw [Letter.test_apply, Letter.test_apply, hy, timeLetter_temporal]
  simp only [Pi.sub_apply, Pi.single_eq_same]
  rfl

private theorem timeWord_entries (s : ℝ) (w : List Letter) :
    Transfer.mapTests (Transfer.shiftTest (ofSpaceTime s 0 0)) (w.map Letter.entry) =
      (w.map (timeLetter s)).map Letter.entry := by
  simp only [Transfer.mapTests, List.map_map]
  congr 1
  funext b
  exact Prod.ext rfl (timeLetter_entry s b)

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

private theorem time_pulse (s : ℝ) (b : Letter) {c : ℝ} (hc : 0 < c) (x : space Q) :
    T.pulse H (timeLetter s b) hc (C s x) = C s (T.pulse H b hc x) := by
  let B := T.op b hc
  have hB : T.op (timeLetter s b) hc = B := rfl
  simp only [Traces.pulse, average_apply, hB, timeLetter_temporal]
  have hmap := ((C (s : ℂ)).restrictScalars ℝ).integral_comp_comm
    (average_integrable H b.temporal_smooth.continuous b.temporal_compact (T.op b hc) x)
  change (∫ u : ℝ, C s (b.temporal u • (C (u : ℂ) * T.op b hc * C (-(u : ℂ))) x)) =
    C s (∫ u : ℝ, b.temporal u • (C (u : ℂ) * T.op b hc * C (-(u : ℂ))) x) at hmap
  refine Eq.trans ?_ hmap
  refine (integral_add_right_eq_self (fun u : ℝ =>
    b.temporal (u - s) • (C (u : ℂ) * B * C (-(u : ℂ))) (C s x)) s).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with u
  have hpre : C ((u + s : ℝ) : ℂ) = C s * C u := by
    rw [add_comm u s, Complex.ofReal_add, H.add (by simp) (by simp)]
  have hpost : C (-((u + s : ℝ) : ℂ)) * C s = C (-(u : ℂ)) := by
    rw [← H.add (by simp) (by simp), Complex.ofReal_add]
    congr 1
    abel
  simp only [add_sub_cancel_right, mul_apply_eq_comp, hpre]
  have he := congrArg (fun D : space Q →L[ℂ] space Q => D x) hpost
  rw [mul_apply_eq_comp] at he
  rw [he]
  exact (((C (s : ℂ)).restrictScalars ℝ).map_smul (b.temporal u) _).symm

private theorem time_product (s : ℝ) (n : ℕ) (w : List Letter) :
    T.product H n (w.map (timeLetter s)) (vacuum Q) = C s (T.product H n w (vacuum Q)) := by
  induction w with
  | nil =>
    simp only [List.map_nil, T.product_nil, one_apply_eq_self]
    exact (H.fixed (by simp)).symm
  | cons b w ih =>
    simp only [List.map_cons, T.product_cons, mul_apply_eq_comp, ih]
    exact time_pulse T H s b (level_pos n) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

/-- The strong lift intertwines Wightman time translations with the real plane clock. -/
theorem time_intertwines (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W) (s : ℝ) (x : E) :
    I ((Transfer.translation hr had hw hW).op (ofSpaceTime s 0 0) x) = C s (I x) := by
  let L := I.toContinuousLinearMap.comp ((Transfer.translation hr had hw hW).op (ofSpaceTime s 0 0))
  let R := (C (s : ℂ)).comp I.toContinuousLinearMap
  have he : L = R := by
    apply ContinuousLinearMap.ext_on (Transfer.letter_total hr had hw hW)
    rintro _ ⟨w,rfl⟩
    change I ((Transfer.translation hr had hw hW).op (ofSpaceTime s 0 0)
      (A.vector (w.map Letter.entry))) = C s (I (A.vector (w.map Letter.entry)))
    rw [Transfer.translation_word, timeWord_entries]
    exact tendsto_nhds_unique_of_eventuallyEq (hI (w.map (timeLetter s)))
      (((C (s : ℂ)).continuous.tendsto _).comp (hI w))
      (Eventually.of_forall fun n => time_product T H s n w)
  exact DFunLike.congr_fun he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
