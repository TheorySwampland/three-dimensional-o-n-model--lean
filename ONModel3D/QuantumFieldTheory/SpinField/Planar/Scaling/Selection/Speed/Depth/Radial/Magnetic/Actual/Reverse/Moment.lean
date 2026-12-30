module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Forecast
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! The clipped predictor is contractive in every finite moment of
the actual moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Meet.Taylor (table kernel)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
variable {p : Letters A} {k l : ℕ} {f g : Test A N}

def normAt (p : Letters A) (k : ℕ) (f : Test A N) : ℝ :=
  lpNorm ((Hilbert.tests p).expand (box N) f) k p.toMeasure

theorem normAt_nonneg (p : Letters A) (k : ℕ) (f : Test A N) : 0 ≤ normAt p k f :=
  lpNorm_nonneg

theorem normAt_mono (p : Letters A) (h : k ≤ l) (f : Test A N) :
    normAt p k f ≤ normAt p l f :=
  (lp_exponent h ⟨Transport.expand_memLp p (box N) f _,le_rfl⟩).2

theorem normAt_power (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k) (f : Test A N) :
    normAt p k f ^ k = (table p hp (box N)).mean (fun x => |f x|^k) := by
  rw [normAt,Spin.expand_power _ hk,Balance.table_integral]

theorem normAt_two (p : Letters A) (f : Test A N) :
    normAt p 2 f = ‖(Hilbert.tests p).expand (box N) f‖ := by
  rw [normAt,← toReal_eLpNorm,Lp.norm_def]
  norm_num

theorem normAt_sub (p : Letters A) (hk : 1 ≤ k) (f g : Test A N) :
    normAt p k (f-g) ≤ normAt p k f+normAt p k g := by
  unfold normAt
  rw [← Meet.Correction.expand_apply,← Meet.Correction.expand_apply,
    ← Meet.Correction.expand_apply,map_sub,Meet.Correction.expand_apply,Meet.Correction.expand_apply,
    sub_eq_add_neg]
  exact (lp_add hk ⟨Transport.expand_memLp p _ f _,le_rfl⟩
    (lp_neg ⟨Transport.expand_memLp p _ g _,le_rfl⟩)).2

theorem normAt_bound (p : Letters A) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) : normAt p k f ≤ B := by
  have h₁ : ∀ᵐ w ∂p.toMeasure, ‖((Hilbert.tests p).expand (box N) f) w‖ ≤ B := by
    filter_upwards [Meet.Terminal.evaluate_word p (box N) f] with w hw
    rw [hw,Real.norm_eq_abs]
    exact hf _
  have h₂ := eLpNorm_le_of_ae_bound (p := (k:ℝ≥0∞)) (Lp.aestronglyMeasurable _) h₁
  rw [measure_univ,ENNReal.one_rpow,one_mul] at h₂
  rw [normAt,← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂).trans_eq (ENNReal.toReal_ofReal hB)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_lift {m : ℕ} (h : N ≤ s) (h' : s ≤ m) (f : Test A N) :
    lift h' (lift h f) = lift (h.trans h') f := rfl

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_self (f : Test A N) : lift le_rfl f = f := rfl

theorem normAt_lift (p : Letters A) (k : ℕ) (h : N ≤ s) (f : Test A N) :
    normAt p k (lift h f) = normAt p k f := by
  have he : (Hilbert.tests p).expand (box s) (lift h f) = (Hilbert.tests p).expand (box N) f :=
    ((Hilbert.tests p).expand_refine (Critical.Cut.box_subset h) f).symm
  rw [normAt,normAt,he]

theorem predict_contract (hk : 1 ≤ k) {j : ℕ} (hj : K.push (q j) = q (j+1)) (f : Test A s) :
    normAt (q (j+1)) k (predict hc hκ hq s j f) ≤ normAt (q j) k f := by
  let h := Critical.Cut.box_subset (Tree.le_combine s r)
  let hK := Meet.Terminal.support hc s
  let hq' := positive (hq j) hκ
  let hq'' := positive (hq (j+1)) hκ
  refine (pow_le_pow_iff_left₀ (normAt_nonneg _ _ _) (normAt_nonneg _ _ _) (show k ≠ 0 by omega)).mp ?_
  rw [normAt_power hq'' hk,normAt_power hq' hk]
  have he : table (q (j+1)) hq'' (box s) =
      (table (q j) hq' (box (Tree.combine s r))).bind (kernel hK) := by
    ext y
    exact ((Meet.Taylor.push hK hq' y).trans (congrArg (fun p => entries p (box s) y) hj)).symm
  rw [he]
  have hu := (post_rpow (table (q j) hq' (box (Tree.combine s r))) (kernel hK)
    (fun x => f (project h x)) (show 1 ≤ (k:ℝ) by exact_mod_cast hk)).trans_eq
      (rpow_lift hq' h f k)
  simp only [Real.rpow_natCast] at hu
  exact hu

theorem along_contract (hk : 1 ≤ k) {j t : ℕ} (h : ∀ i < t, K.push (q (j+i)) = q (j+i+1))
    (f : Test A s) : normAt (q (j+t)) k (along (predict hc hκ hq s) j t f) ≤ normAt (q j) k f := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [along,LinearMap.comp_apply]
    exact (predict_contract hc hκ hq hk (h t (Nat.lt_succ_self _)) _).trans
      (ih fun i hi => h i (by omega))

theorem clipped_contract (hk : 1 ≤ k) {t : ℕ} (ht : ∀ i < t, K.push (q i) = q (i+1))
    (h : N ≤ s) (f : Test A N) :
    normAt (q t) k (Spatial.clipped hc hκ hq h f t) ≤ normAt (q 0) k f := by
  induction t with
  | zero => exact (normAt_lift (q 0) k h f).le
  | succ t ih =>
    exact (predict_contract hc hκ hq hk (ht t (Nat.lt_succ_self _))
      (Spatial.clipped hc hκ hq h f t)).trans (ih fun i hi => ht i (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
