module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product

/-! Opening the cuts leaves products of ordinary words and template
entries. Use the finite radius to change the entire product at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Real

/-- A slot is one ordinary magnetic word or one entry of an inverse
template, with all three evaluations in identical units. -/
structure Slot where
  series : PowerSeries ℝ
  prediction : ℝ
  actual : ℝ
  cost : ℝ

/-- A summand after opening the cuts and fixing the template positions. -/
structure Piece where
  I : Type
  slots : Finset I
  factor : I → Slot

namespace Piece

variable (P : Piece) {m : ℕ} {r δ : ℝ}

def series := ∏ i ∈ P.slots, (P.factor i).series
def prediction := ∏ i ∈ P.slots, (P.factor i).prediction
def actual := ∏ i ∈ P.slots, (P.factor i).actual
def cost := ∏ i ∈ P.slots, (1 + 2 * (P.factor i).cost)

def Accurate (m : ℕ) (r δ : ℝ) : Prop :=
  ∀ i ∈ P.slots, radius realNorm m r (P.factor i).series ≤ (P.factor i).cost ∧
    |(P.factor i).prediction - WordJet.read m (P.factor i).series| ≤ δ

def Recovered (δ : ℝ) : Prop :=
  ∀ i ∈ P.slots, |(P.factor i).prediction| ≤ (P.factor i).cost ∧
    |(P.factor i).actual - (P.factor i).prediction| ≤ δ

theorem read_bound (h : P.Accurate m r δ) (hr : 1 ≤ r)
    (hd : (r⁻¹) ^ (m+1) ≤ δ) (hu : δ ≤ 1) :
    |WordJet.read m P.series - P.prediction| ≤ δ * P.cost := by
  rw [abs_sub_comm]
  exact read_product (N := realNorm) (by simp) hr hd hu P.slots
    (fun i => (P.factor i).series) (fun i => (P.factor i).prediction)
    (fun i => (P.factor i).cost) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)

theorem recovery_bound (h : P.Recovered δ) (hd : 0 < δ) (hu : δ ≤ 1) :
    |P.prediction - P.actual| ≤ δ * P.cost := by
  have hr : 1 ≤ δ⁻¹ := (one_le_inv₀ hd).mpr hu
  have hs : ((δ⁻¹)⁻¹) ^ (0+1) ≤ δ := by simp
  have ht := read_product (N := realNorm) (by simp) hr hs hu P.slots
    (fun i => PowerSeries.C (P.factor i).prediction) (fun i => (P.factor i).actual)
    (fun i => (P.factor i).cost)
    (fun i hi => by simpa only [radius_C, realNorm_eq] using (h i hi).1)
    (fun i hi => by simpa only [read_C, realNorm_eq] using (h i hi).2)
  rw [← map_prod, read_C, realNorm_eq] at ht
  rw [abs_sub_comm]
  exact ht

end Piece

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
