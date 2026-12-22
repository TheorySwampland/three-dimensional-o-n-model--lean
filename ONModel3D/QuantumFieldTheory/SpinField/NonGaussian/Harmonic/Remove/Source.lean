module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Exchange

/-! For a double source orient every other dipole in the reverse direction. The remaining negative labels are listed after cancellation at the source and at each negative double. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

def source (x y : ι → Site) (i j : ι) : Site := if i = j then x j else y j

def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : ι → Site)
    (V : ι → ι → ℝ) (U B : ℝ) :=
  ∀ b a : ι → Site, (∀ i, (b i = x i ∧ a i = y i) ∨ (b i = y i ∧ a i = x i)) →
    Input ν b a V U B

theorem Uniform.base (h : Uniform ν x y V U B) : Input ν x y V U B :=
  h x y fun _ => .inl ⟨rfl,rfl⟩

theorem Uniform.orient (h : Uniform ν x y V U B) (i : ι) :
    Input ν (source x y i) (source y x i) V U B :=
  h _ _ fun j => by by_cases he : i = j <;> simp [source,he]

open scoped Classical
namespace Label

def minus (x y : Site) : Label → List Site
  | neg | dipNeg => [x]
  | tipNeg | dipPos | twoPosTip => [y]
  | _ => []

def plus (x y : Site) : Label → Site
  | pos | dipPos => x
  | _ => y

def neutral : Label → Label
  | pos | tipPos | neg | tipNeg => empty
  | dipPos => tipNeg
  | dipNeg => neg
  | _ => empty

def reduce : Label → Label
  | twoPos => pos
  | twoPosTip => dipPos
  | twoNeg => neg
  | twoNegTip => dipNeg
  | _ => empty

def target (x y : Site) : Label → List Site
  | twoNeg => [x,y]
  | twoNegTip => [x]
  | s => minus x y s

def Ordinary (q : Label) := ¬ q.Heavy ∧ ¬ q.flip.Heavy

theorem other (h : s.Ordinary) (x y : Site) :
    ∃ L : List Site, atom x y s = labels L / labels (minus x y s) := by
  have ht : s = empty ∨ s = pos ∨ s = neg ∨ s = tipPos ∨ s = tipNeg ∨
      s = dipPos ∨ s = dipNeg := by cases s <;> simp_all [Ordinary,Heavy,flip]
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[],by simp [atom,minus]⟩
  · exact ⟨[x],by simp [atom,minus]⟩
  · exact ⟨[],by simp [atom,minus]⟩
  · exact ⟨[y],by simp [atom,minus]⟩
  · exact ⟨[],by simp [atom,minus]⟩
  · exact ⟨[x],by simp [atom,minus]⟩
  · exact ⟨[y],by simp [atom,minus]⟩

theorem from_light (h : s.Light) (x y : Site) :
    atom x y s / evaluation (plus x y s) = labels [] / labels (minus x y s) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [atom,plus,minus]

theorem from_heavy (h : s.Heavy) (x y : Site) :
    ∃ L : List Site, atom x y s / (evaluation x/evaluation y) / evaluation x = labels L := by
  rcases h with rfl|rfl
  · refine ⟨[y],?_⟩
    simp only [atom,sq,labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  · exact ⟨[],by simp [atom,sq]⟩
end Label

namespace Label

theorem residual (s : Label) (x y : Site) :
    ∃ L : List Site, atom x y s / (if s.flip.Heavy then evaluation y / evaluation x else 1) =
      labels L / labels (target x y s) := by
  by_cases h : s.Ordinary
  · have he : target x y s = minus x y s := by
      cases s <;> simp_all [target,Ordinary,Heavy,flip]
    rw [ite_eq_right h.2,div_one,he]
    exact other h x y
  have hn : s = twoPos ∨ s = twoPosTip ∨ s = twoNeg ∨ s = twoNegTip := by
    cases s <;> simp_all [Ordinary,Heavy,flip]
  rcases hn with rfl|rfl|rfl|rfl
  · exact ⟨[x,x],by simp [atom,target,minus,Heavy,flip,sq]⟩
  · exact ⟨[x,x],by simp [atom,target,minus,Heavy,flip,sq]⟩
  · refine ⟨[],?_⟩
    simp only [atom,target,flip,Heavy,true_or,ite_true,labels_cons,labels_nil,mul_one,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_inv,ofMul_one]
    abel
  · exact ⟨[],by simp [atom,target,Heavy,flip,sq]⟩

end Label

def loaded (p : ι → Label) (i : ι) := insert i (Finset.univ.filter fun j => (p j).flip.Heavy)

theorem mem_loaded : j ∈ loaded p i ↔ j = i ∨ (p j).flip.Heavy := by
  simp [loaded]

def pads (x y : ι → Site) (p : ι → Label) (i : ι) :=
  background (source x y i) (source y x i) (loaded p i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
