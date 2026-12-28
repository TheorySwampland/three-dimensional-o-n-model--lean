module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Cell

/-! A nonlinear initial height at the true entrance of a long block. The partial height is read after the first j waves of the current interval. Both the observation cube and the old slope retain the original parent center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology

structure Layer where
  K : ℝ
  δ : ℝ
  k₀ : ℕ
  k : ℕ
  J : ℕ
  old : List Segment
  s : Segment
  anchor : Site
  F : Space → ℝ
  diff : Differentiable ℝ F
  smooth : Continuous (fderiv ℝ F)

namespace Layer

variable (p : Layer)

structure Valid : Prop where
  large : 8 ≤ p.K
  positive : 0 < p.δ
  short : 0 < p.k₀
  long : 0 < p.k
  small : p.δ + 1/(p.k₀:ℝ)^2 ≤ 1/1000000
  kind : p.s.long = true
  schedule : ∃ X η N, Admissible X η p.k₀ p.k p.J N (p.old ++ [p.s]) ∧
    Variation p.F N (48*p.δ)

def θ : ℝ := p.δ / p.k

def index (j : ℕ) := p.s.v - j

def size (j : ℕ) := (2:ℝ)^(p.index j)

def origin : Space := center p.s.v p.anchor

def initial (ω : Table) := Surface.level p.F ω p.δ p.k₀ p.k p.old

def gradient (ω : Table) := fderiv ℝ (p.initial ω) p.origin

def level (j : ℕ) (ω : Table) := p.initial ω ∘ block ω p.θ p.s.v j

def fine (j : ℕ) : Prop := 100 * (p.K + 6) ≤ (2:ℝ)^j

def near (j : ℕ) (b : Site) : Prop :=
  Inside p.origin (p.size 0/2 + p.size j) (point b)

def hit (j : ℕ) (b z : Site) : Prop :=
  Inside (point b) ((p.K+4) * p.size j) (point z)

def safe (j : ℕ) (ω : Table) (b z : Site) : Prop :=
  Inside p.origin (8 * p.size 0) (point z) →
    p.level j ω (point z) ≤ p.level j ω (point b) + 30 * p.size j * ‖p.gradient ω‖

def passes {I : Type} (loc : I → Site) (j : ℕ) (ω : Table) (b : Site) (w : List I) :=
  First (p.hit j b ∘ loc) (p.safe j ω b ∘ loc) w

variable {p}

@[simp] theorem index_zero (p : Layer) : p.index 0 = p.s.v := by simp [index]
@[simp] theorem size_zero (p : Layer) : p.size 0 = (2:ℝ)^p.s.v := by simp [size]
theorem size_pos (p : Layer) (j : ℕ) : 0 < p.size j := by unfold size; positivity

theorem antitone (p : Layer) : Antitone p.size :=
  fun _ _ h => dyadic_le (Nat.sub_le_sub_left h _)

theorem size_le (p : Layer) (j : ℕ) : p.size j ≤ p.size 0 := p.antitone (Nat.zero_le j)

theorem ratio {h j : ℕ} (hh : h ≤ j) (hj : j ≤ p.s.v) :
    p.size h = (2:ℝ)^(j-h) * p.size j := by
  rw [size,size,← pow_add,index,index,show j-h+(p.s.v-j) = p.s.v-h by omega]

theorem Valid.length (hp : p.Valid) : p.s.u + p.k = p.s.v := by
  obtain ⟨X,η,N,h,_⟩ := hp.schedule
  have h₀ := h.valid p.s (by simp)
  rw [Segment.Valid,hp.kind] at h₀
  exact h₀.1

theorem Valid.le (hp : p.Valid) : p.k ≤ p.s.v := hp.length ▸ Nat.le_add_left _ _

theorem Valid.cost (hp : p.Valid) : amplitude p.δ p.k₀ p.k p.s = p.θ := by
  simp [amplitude,hp.kind,θ]

theorem Valid.layers_eq (hp : p.Valid) : layers p.k p.s = p.k := by simp [layers,hp.kind]

theorem Valid.partial_eq (hp : p.Valid) (j : ℕ) (ω : Table) :
    p.level j ω = Surface.partialLevel p.F ω p.δ p.k₀ p.k p.old p.s j := by
  rw [Surface.partialLevel,hp.cost]
  rfl

theorem Valid.last (hp : p.Valid) (ω : Table) :
    p.level p.k ω = Surface.level p.F ω p.δ p.k₀ p.k (p.old ++ [p.s]) := by
  rw [hp.partial_eq,← Surface.partial_end, hp.layers_eq]

theorem Valid.scale {j : ℕ} (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j) :
    (p.K+6) * p.size j ≤ p.size 0 / 100 := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hf (p.size_pos j).le).trans_eq ?_
  simpa using (ratio (p := p) (Nat.zero_le j) (hj.trans hp.le)).symm

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
