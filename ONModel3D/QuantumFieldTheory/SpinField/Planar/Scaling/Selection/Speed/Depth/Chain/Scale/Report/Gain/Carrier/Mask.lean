module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Outer

/-! Replace the observed center by private, spin-independent letters while
retaining the true center and exterior as the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word Joint Model)
open Stress.Fixed.Construction.Mesh.Root
open UniqueCFT.Report (Law)
open scoped ProbabilityTheory Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L : ℕ}

def mask (P : Sensor A c L) (b : Law A) (m : ℕ) : Sensor A c L where
  read σ i := if i ∈ box m then b else P.read σ i
  measurable i a := by
    by_cases hi : i ∈ box m
    · simpa only [ite_eq_left hi] using (measurable_const : Measurable (fun _ : Ω => b.mass a))
    · simpa only [ite_eq_right hi] using P.measurable i a
  support i a := by
    by_cases hi : i ∈ box m
    · intro σ τ _
      simp only [ite_eq_left hi]
    · simpa only [ite_eq_right hi] using P.support i a

theorem mask_read_of_mem (P : Sensor A c L) (b : Law A) {m : ℕ} (σ : Ω)
    {i : Site} (hi : i ∈ box m) :
    (mask P b m).read σ i = b := ite_eq_left hi

theorem mask_read_of_notMem (P : Sensor A c L) (b : Law A) {m : ℕ} (σ : Ω)
    {i : Site} (hi : i ∉ box m) :
    (mask P b m).read σ i = P.read σ i := ite_eq_right hi

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem mask_small {P : Sensor A c L} {b : Law A} {m n : ℕ} {δ : ℝ}
    (h : P.Small n (domain n) δ) :
    (mask P b m).Small n (domain n \ box (m + 3)) δ := by
  have hc : (mask P b m).Close P (domain n \ box (m + 3)) 0 := by
    intro v hv i hi
    have hvi := (Block.mem_move_box v i 3).mp hi
    have him : i ∉ box m := by
      intro hmem
      apply (Finset.mem_sdiff.mp hv).2
      rw [Critical.mem_box_norm, Nat.cast_add, Nat.cast_ofNat]
      have ht := (norm_add_le (v - i) i).trans
        (add_le_add ((norm_sub_rev v i).trans_le hvi) (Critical.mem_box_norm.mp hmem))
      rw [add_comm]
      simpa only [sub_add_cancel, Nat.cast_ofNat] using ht
    simp [Sensor.distance, mask_read_of_notMem P b _ him]
  have hh : P.Small n (domain n \ box (m + 3)) δ :=
    fun v hv => h v (Finset.mem_sdiff.mp hv).1
  simpa only [mul_zero, add_zero] using hc.small le_rfl hh

def mask_left (P : Sensor A c L) (m : ℕ) : Kernel Ω (Word A m) :=
  readout P (box m) id

def mask_right (P : Sensor A c L) (n N : ℕ) : Kernel Ω (↥(outer n N) → A) :=
  readout P (outer n N) id

instance mask_left_markov (P : Sensor A c L) (m : ℕ) : IsMarkovKernel (mask_left P m) :=
  readout_markov _ _ _

instance mask_right_markov (P : Sensor A c L) (n N : ℕ) :
    IsMarkovKernel (mask_right P n N) :=
  readout_markov _ _ _

def sample (P : Sensor A c L) (b : Law A) (m n N : ℕ) (ν : ProbabilityMeasure Ω) :
    Measure (Word A n × Word A m × (↥(outer n N) → A)) :=
  (coins (mask P b m) (box n) ×ₖ (mask_left P m ×ₖ mask_right P n N)) ∘ₘ ν.toMeasure

instance sample_probability (P : Sensor A c L) (b : Law A) (m n N : ℕ)
    (ν : ProbabilityMeasure Ω) : IsProbabilityMeasure (sample P b m n N ν) := by
  unfold sample
  infer_instance

theorem mask_joint (P : Sensor A c L) (b : Law A) (m n N : ℕ)
    (ν : ProbabilityMeasure Ω) :
    Joint (mask P b m) ν (sample P b m n N ν) (fun p => p.2.1) (fun p => p.2.2)
      Prod.fst (fun _ => mask_left P m) (fun _ => mask_right P n N) := by
  refine ⟨fun _ => inferInstance, fun _ => inferInstance, ?_⟩
  intro y D hD
  rw [show (fun p : Word A n × Word A m × (↥(outer n N) → A) => (p.1, p.2.1, p.2.2)) =
    id from rfl, Measure.map_id, sample,
    Recovery.Letter.composed_real _ _ ((measurableSet_singleton _).prod hD)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Kernel.prod_apply, measureReal_prod_prod, coins_mass]
  rfl

def mask_model (P : Sensor A c L) (b : Law A) (m n N : ℕ) (ν : ProbabilityMeasure Ω)
    {δ : ℝ} (h : (mask P b m).Small n (domain n) δ) :
    Model ν (sample P b m n N ν) (fun p => p.2.1) (fun p => p.2.2) Prod.fst m δ where
  origin := c
  radius := L
  sensor := mask P b m
  left _ := mask_left P m
  right _ := mask_right P n N
  joint := mask_joint P b m n N ν
  near _ := readout_support P (box m) id
  far _ := by
    intro σ τ he
    apply readout_support P (outer n N) id
    intro i hi
    exact he i fun hj => (Finset.mem_sdiff.mp (Block.mem_region.mp hi)).2
      (Critical.Cut.box_subset (Nat.sub_le n 4) (Block.mem_region.mp hj))
  small := h

def mask_model_one (P : Sensor A c L) (b : Law A) (m n N : ℕ) (ν : ProbabilityMeasure Ω) :
    Model ν (sample P b m n N ν) (fun p => p.2.1) (fun p => p.2.2) Prod.fst m 1 :=
  mask_model P b m n N ν fun v _ =>
    (le_abs_self _).trans (((mask P b m).average_test n v).mean _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
