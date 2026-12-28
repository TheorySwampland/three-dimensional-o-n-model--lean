module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Auxiliary

/-! After returning to the roots, the output with the extra positive
leg is paid by one double-root bound and one split positive pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Arm
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E]
    (g : Bridge.Graph I E) {x y a b : I} {T : List I} {M N d : ℝ}

def Cost (x y : I) (T A B L : List I) (C : ℝ) : Prop :=
  ∀ (i j : I) (R : List I), L.Perm (i::j::R) →
    kernel g 1 (output (x,x) [i,j] T) * kernel g 1 (output (y,y) A (i::j::B)) ≤ C

structure Root (x a b : I) (T : List I) (d M N : ℝ) : Prop where
  lower : d ≤ kernel g 1 (evaluation x / evaluation b)
  double : ∀ i ∈ b::T, ∀ j ∈ b::T, kernel g 1 (plain (x,x) i j) ≤ M
  apart : ∀ i ∈ b::T, ∀ j ∈ b::T, kernel g 1 (plain (x,a) i j) ≤ N

variable {g}

theorem Root.extra_le (h : Root g x a b T d M N) (hd : 0 < d)
    {R : List I} (hr : R.length = 3) (hs : R ⊆ b::T) :
    kernel g 1 (extra (x,x) a R) ≤ 3 * (M * N) / d := by
  rw [le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left h.lower (nonneg g 1 _)).trans
    (triple g hr 1 x a b
      (fun _ hu => h.double _ List.mem_cons_self _ (hs hu))
      (fun _ hu _ hv => h.apart _ (hs hu) _ (hs hv)))

theorem ordinary_cost (hd : 0 < d) (ht : T.length = 4)
    (hx : Root g x a b T d M N) (hy : Root g y a b T d M N) :
    Cost g x y T [a] [b] (a::T) (M * (3 * (M * N) / d)) := by
  intro i j R hp
  obtain ⟨u,v,w,z,hT,h⟩ := partners ht hp
  have hu : u ∈ b::T := List.mem_cons_of_mem _ (hT.mem_iff.mpr (by simp))
  have hv : v ∈ b::T := List.mem_cons_of_mem _ (hT.mem_iff.mpr (by simp))
  have hw : w ∈ b::T := List.mem_cons_of_mem _ (hT.mem_iff.mpr (by simp))
  have hz : z ∈ b::T := List.mem_cons_of_mem _ (hT.mem_iff.mpr (by simp))
  have hl : output (x,x) [i,j] T = left (x,x) T i j := by
    simp only [output,left,labels_cons,labels_nil,mul_one]
  have hr : output (y,y) [a] (i::j::[b]) = right (y,y) a b i j := by
    simp only [output,right,labels_cons,labels_nil,mul_one]
    rw [← mul_assoc (evaluation i),mul_comm _ (evaluation b)]
  rw [hl,hr]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂,mul_comm]
    have hb := hy.double b List.mem_cons_self u hu
    exact mul_le_mul hb (hx.extra_le hd rfl (by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact hv
      · exact hw
      exact hz)) (nonneg g _ _) ((nonneg g _ _).trans hb)
  rw [h₁,h₂]
  have hb := hx.double w hw z hz
  exact mul_le_mul hb (hy.extra_le hd rfl (by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact List.mem_cons_self
    · exact hu
    exact hv)) (nonneg g _ _) ((nonneg g _ _).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
