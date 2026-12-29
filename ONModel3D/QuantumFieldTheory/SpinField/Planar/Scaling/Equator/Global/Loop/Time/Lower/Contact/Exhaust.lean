module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Charge
public import UniqueCFT.Entropy.Contact.Arm
import Mathlib.Tactic.Positivity

/-! Exhaust the physical arms with the common central disk fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- Disks are left intact during the inner exhaustion of an arm. -/
def Exhausts (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ A : Set ℂ, IsOpen A → ∀ D : VonNeumannAlgebra H, ∃ U : ℕ → Set ℂ,
    (∀ i, IsOpen (U i)) ∧ (∀ i, closure (U i) ⊆ A) ∧
      Inner Ω (fun i => join D (M (U i))) (join D (M A))

theorem contact_bound (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hf : Exhausts Ω M) (hd : Detected Ω M t x U s u v) :
    cutContact Ω M (exp s) 0 (u*exp s) (v*exp s) ≤ ENNReal.ofReal (e u + e v - e (u+v)) := by
  let A := leftArm (exp s) (u*exp s)
  let B := rightArm (exp s) (v*exp s)
  let D := ball (0:ℂ) (exp s)
  have ha : IsOpen A := by
    unfold A
    rw [← leftAt_zero]
    exact isOpen_leftAt _ _ _
  have hb : IsOpen B := by
    unfold B
    rw [← rightAt_zero]
    exact isOpen_rightAt _ _ _
  obtain ⟨L,hl,hl',hi⟩ := hf A ha (M D)
  obtain ⟨R,hr,hr',hj⟩ := hf B hb (M D)
  have ha' : Bornology.IsBounded A := (window_openWing ..).bounded
  have hb' : Bornology.IsBounded B := (window_openWing ..).bounded
  have hL (i) : L i ⊆ A := subset_closure.trans (hl' i)
  have hR (i) : R i ⊆ B := subset_closure.trans (hr' i)
  have hda : Disjoint D A := Set.disjoint_left.mpr
    fun _ hd ha => ha.2 (ball_subset_closedBall hd)
  have hdb : Disjoint D B := Set.disjoint_left.mpr
    fun _ hd hb => hb.2 (ball_subset_closedBall hd)
  have hab : Disjoint A B := left_right_disjoint _ (mul_pos hu (exp_pos _)).le
    (mul_pos hv (exp_pos _)).le
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  apply charge_le_of_exhaustion hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix B hb hb') (fun i => hm.matrix _ (hl i) (ha'.subset (hL i)))
    (fun i => hm.matrix _ (hr i) (hb'.subset (hR i))) (fun i => hm.isotone (hL i))
    (fun i => hm.isotone (hR i)) hi hj (hm.locality hda)
    ((hm.locality hdb).join_left (hm.locality hab))
  intro i j
  exact interior_bound hν hU hx he hu hv hΩ hm hd
    ⟨⟨(hl i).measurableSet,ha'.subset (hL i)⟩,
      ⟨(hr j).measurableSet,hb'.subset (hR j)⟩,hl' i,hr' j⟩ (hl i) (hr j)

theorem real_contact (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hf : Exhausts Ω M) (hd : Detected Ω M t x U s u v) :
    netContact Ω M (exp s) (u*exp s) (v*exp s) ≤ e u + e v - e (u+v) := by
  have hs := Plane.strip hν
  have hn : 0 ≤ e u + e v - e (u+v) :=
    ge_of_tendsto (contact_limit hν hx he hu hv)
      (.of_forall fun _ => contact_nonneg hs.submod hs.translate _ (by positivity) (by positivity))
  rw [netContact_eq _ _ _ (by positivity) (by positivity)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (contact_bound hν hU hx he hu hv hΩ hm hf hd)).trans_eq (ENNReal.toReal_ofReal hn)

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
