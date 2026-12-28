module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Window

/-! From agreement on each tile of a free box to agreement on
its entire local word. All constants are independent of the size
of the alphabet and of the number of terminal observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Gap.Report (Test)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c v : Site} {L n : ℕ} {V : Finset Site} {δ : ℝ}
    (P Q : Sensor A c L)

def distance (i : Site) (σ : Ω) := ∑ a, |(P.read σ i).mass a - (Q.read σ i).mass a|

theorem distance_test (i : Site) : Test (P.distance Q i) 2 := by
  refine ⟨Finset.measurable_sum _ (fun a _ => ((P.measurable i a).sub
    (Q.measurable i a)).abs),fun σ => ?_⟩
  rw [distance,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have h (a : A) := abs_sub ((P.read σ i).mass a) ((Q.read σ i).mass a)
  simp only [abs_of_pos ((P.read σ i).positive _),abs_of_pos ((Q.read σ i).positive _)] at h
  exact (Finset.sum_le_sum (fun a _ => h a)).trans (by
    rw [Finset.sum_add_distrib,(P.read σ i).total,(Q.read σ i).total,one_add_one_eq_two])

def Close (V : Finset Site) (δ : ℝ) : Prop :=
  ∀ v ∈ V, ∀ i ∈ move v (box 3),
    (∫ σ, P.distance Q i σ ∂(free c L v).toMeasure) ≤ δ

def discrepancy (n : ℕ) (v : Site) (σ : Ω) :=
  ∑ w : LocalWord A n v, |(P.slice n v σ).mass w - (Q.slice n v σ).mass w|

theorem slice_test (w : LocalWord A n v) : Test (fun σ => (P.slice n v σ).mass w) 1 :=
  ⟨Finset.measurable_prod _ fun i _ => P.measurable i.val.val (w i),fun σ =>
    (abs_of_pos ((P.slice n v σ).positive w)).trans_le ((P.slice n v σ).le_one w)⟩

theorem discrepancy_integrable (n : ℕ) (v : Site) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (P.discrepancy Q n v) μ :=
  integrable_finsetSum _ fun w _ =>
    (((P.slice_test w).integrable μ).sub ((Q.slice_test w).integrable μ)).abs

theorem rows_card (n : ℕ) (v : Site) : (rows n v).card ≤ (box 3).card := by
  refine le_trans ?_ (show (move v (box 3)).card ≤ (box 3).card from (Finset.card_map ..).le)
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun _ h => (Finset.mem_filter.mp h).2) Subtype.val_injective.injOn

variable {P Q}

theorem Close.discrepancy_le (h : P.Close Q V δ) (hδ : 0 ≤ δ) (n : ℕ) (hv : v ∈ V) :
    (∫ σ, P.discrepancy Q n v σ ∂(free c L v).toMeasure) ≤ (box 3).card * δ := by
  let μ := (free c L v).toMeasure
  have hi (i : ↥(rows n v)) (_ : i ∈ Finset.univ) :=
    (P.distance_test Q i.val.val).integrable μ
  refine (integral_mono (P.discrepancy_integrable Q n v μ)
    (integrable_finsetSum _ hi) ?_).trans ?_
  · intro σ
    exact Change.array_le (fun i : ↥(rows n v) => P.read σ i.val.val)
      (fun i => Q.read σ i.val.val)
  rw [integral_finsetSum _ hi]
  have hu (i : ↥(rows n v)) : i.val.val ∈ move v (box 3) := by
    have ht := Finset.mem_filter.mp i.property
    exact ht.2
  refine (Finset.sum_le_card_nsmul _ _ δ (fun i _ => h v hv i.val.val (hu i))).trans ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rows_card n v)) hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
