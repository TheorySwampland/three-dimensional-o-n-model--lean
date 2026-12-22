module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Source

/-! Exact costs for sending and receiving one ordinary leg. A double can give an additional auxiliary leg and still decrease the total degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

def singleRate (U : ℝ) := (2*Real.sqrt U)⁻¹
def doubleRate (U B : ℝ) := Real.sqrt U / (2*B)

namespace Label

theorem heavy_take (h : s.Heavy) (x y : Site) (hB : 0 < B) (hU : 0 < U) :
    s.reduce.degree + 2 = s.degree ∧
    atom x y s.reduce = atom x y s / evaluation x ∧
    fee U B s.reduce = doubleRate U B * fee U B s := by
  rcases h with rfl|rfl
  · simp only [reduce,atom,fee,doubleRate]
    exact ⟨rfl,by simp [sq],by field_simp; norm_num⟩
  · simp only [reduce,atom,fee,doubleRate]
    exact ⟨rfl,by rw [div_right_comm]; simp [sq],by field_simp; rw [Real.sq_sqrt hU.le]⟩

theorem heavy_give (h : s.flip.Heavy) (x y : Site) (hB : 0 < B) (hU : 0 < U) :
    s.reduce.degree + 2 = s.degree ∧
    atom x y s.reduce = atom x y s * evaluation x ∧
    fee U B s.reduce = doubleRate U B * fee U B s := by
  have he : s = twoNeg ∨ s = twoNegTip := by cases s <;> simp_all [Heavy,flip]
  rcases he with rfl|rfl
  · simp only [reduce,atom,fee,doubleRate]
    exact ⟨rfl,by simp [sq],by field_simp; norm_num⟩
  · simp only [reduce,atom,fee,doubleRate]
    refine ⟨rfl,?_,by field_simp; rw [Real.sq_sqrt hU.le]⟩
    rw [sq]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel

theorem light_take (h : s.Light) (x y : Site) (hU : 0 < U) (B : ℝ) :
    s.neutral.degree + 1 = s.degree ∧
    atom x y s.neutral = atom x y s / evaluation (plus x y s) ∧
    fee U B s.neutral = singleRate U * fee U B s := by
  rcases h with rfl|rfl|rfl|rfl <;>
    refine ⟨rfl,by simp [neutral,atom,plus],?_⟩ <;>
    simp only [neutral,fee,singleRate] <;> field_simp <;> rw [Real.sq_sqrt hU.le] <;> norm_num

def give : Label → Label
  | dipPos => pos
  | dipNeg => tipPos
  | twoPosTip => twoPos
  | _ => empty

theorem light_give {x y : Site} (h : v ∈ minus x y s) (hU : 0 < U) (B : ℝ) :
    s.give.degree + 1 = s.degree ∧
    atom x y s.give = atom x y s * evaluation v ∧
    fee U B s.give = singleRate U * fee U B s ∧ (v = x ∨ v = y) := by
  cases s <;> simp only [minus,List.mem_singleton,List.not_mem_nil] at h
  all_goals
    subst v
    refine ⟨rfl,by simp [give,atom],?_,by simp⟩
    simp only [give,fee,singleRate]
    field_simp
  all_goals norm_num [Real.sq_sqrt hU.le]

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
