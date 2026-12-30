module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The strong mixture distance controls the log change on the entire
record, including all the private draws of a block update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open Meet.Taylor (loss logChange)
open Meet.Reading (positive)
open MeasureTheory
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped grouped_mass)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k a J m N : ℕ} {κ y δ : ℝ}

def logLevel (κ : ℝ) (a n : ℕ) (y : ℝ) := 2 * loss κ (box n) * ((1+(n:ℝ))^a * y)

theorem level_pos (κ : ℝ) (a n : ℕ) (hy : 0 < y) : 0 < logLevel κ a n y := by
  unfold logLevel loss
  positivity

theorem distance_close (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (hJ : 0 < J) (hd : distance (2*J) a p q ≤ y) (n : ℕ) :
    Close (table p (positive hp hκ) (box n)) (table q (positive hq hκ) (box n))
      J (loss κ (box n)) (logLevel κ a n y) := by
  have hj : 0 < 2*J := by omega
  have hd₀ := distance_nonneg (2*J) a p q
  have hy := hd₀.trans hd
  have ht : 0 ≤ (1+(n:ℝ))^a := by positivity
  have hb := Meet.Taylor.loss_nonneg κ (box n)
  have he := Meet.Taylor.mixture hκ hp hq (box n) (2*J)
  rw [Meet.Taylor.symmetric] at he
  have hu : 2 * loss κ (box n) ^ (2*J) * (Meet.Reading.record p q (box n)).moment (2*J) ≤
      logLevel κ a n y ^ (2*J) := by
    rw [logLevel,mul_pow,mul_pow]
    have hm := (moment_le hj a p q n).trans (pow_le_pow_left₀ (mul_nonneg ht hd₀)
      (mul_le_mul_of_nonneg_left hd ht) _)
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * loss κ (box n) ^ (2*J))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) hj.ne') (by positivity)) (by positivity)
  refine ⟨hb,fun x => ?_,⟨by unfold logLevel; positivity,?_⟩,⟨by unfold logLevel; positivity,?_⟩⟩
  · obtain ⟨u,v⟩ := Meet.Taylor.floor_log hκ hp (box n) x
    obtain ⟨s,t⟩ := Meet.Taylor.floor_log hκ hq (box n) x
    change |log (entries p (box n) x / entries q (box n) x)| ≤ _
    rw [Real.log_div (positive hp hκ _ _).ne' (positive hq hκ _ _).ne',loss]
    exact abs_le.mpr ⟨by linarith only [u,t],by linarith only [v,s]⟩
  · refine le_trans ?_ (he.trans hu)
    exact le_add_of_nonneg_left (Law.mean_nonneg _ fun _ => by positivity)
  · refine le_trans ?_ (he.trans hu)
    exact le_add_of_nonneg_right (Law.mean_nonneg _ fun _ => by positivity)

theorem block_image (p : Letters A) (hp : ∀ V x, 0 < entries p V x) (m N : ℕ) :
    Image (table p hp (box (combine N m))) (blockTable p hp m N) (group A N m) := by
  refine image_equiv _ fun x => ?_
  simp only [blockTable,table,Equiv.symm_apply_apply]

theorem block_close (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (hJ : 0 < J) (hd : distance (2*J) a p q ≤ y) (m N : ℕ) :
    Close (blockTable p (positive hp hκ) m N) (blockTable q (positive hq hκ) m N)
      J (loss κ (box (combine N m))) (logLevel κ a (combine N m) y) := by
  refine (distance_close hκ hp hq hJ hd (combine N m)).send
    (block_image p _ m N) (block_image q _ m N) fun x => ?_
  simp only [logChange,blockTable,table,Equiv.symm_apply_apply]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : ℕ} {P : Sensor A 0 L}

theorem table_field (h : Reported ν p P κ δ) (N : ℕ) :
    table p h.entries_pos (box N) = field ν P (box N) := by
  ext x
  exact (h.mass N x).symm

theorem block_field (h : Reported ν p P κ δ) (m N : ℕ) :
    blockTable p h.entries_pos m N = field ν (grouped P m) (box N) := by
  ext x
  obtain ⟨y,rfl⟩ := (group A N m).surjective x
  rw [field_box]
  simp only [blockTable,Equiv.symm_apply_apply,← h.mass,Recovery.Letter.Sensor.mass,grouped_mass]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
