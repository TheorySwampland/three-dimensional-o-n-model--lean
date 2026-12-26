module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Base

/-! Normal distances of the marks from the mirror at their original layer depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def layer (A : Layout B f) (r : Fin n → Fin B) : Tag f n → Fin B := Sum.elim A.l r

def depth (A : Layout B f) (r : Fin n → Fin B) (a : Tag f n) := A.w (layer A r a)

theorem bounds (h : A.Good g W R k K ε b) (r : Fin n → Fin B) (a : Tag f n) :
    g ≤ depth A r a ∧ depth A r a ≤ W := h.layers.depth _

variable {a : Tag f n}

theorem Base.ordinary (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (ha : a ∈ D) (ho : a ∉ A.except n) (t : Bool) :
    point z a t ∈ front₀ A.p (depth A r a) (2*depth A r a) R := by
  apply h.layers.range (layer A r a)
  have hv := (mem_sample.1 hz.domain).1 a ha
  cases a with
  | inl l =>
    have hv' : z (.inl l) ∈ fineSet (A.V l) := hv
    apply (h.ordinary l (by simpa [Layout.except] using ho)).2.2.1
    cases t
    · exact (mem_product.1 (mem_product.1 hv').2).1
    · exact (mem_product.1 hv').1
  | inr l =>
    have hv' : z (.inr l) ∈ coarseSet K (A.S (r l)) := hv
    cases t
    · exact (mem_product.1 (mem_product.1 hv').2).1
    · exact (mem_product.1 hv').1

theorem Base.shift (hz : Base A K W r D ξ z) (ha : a ∈ D) : |(z a).2.2| ≤ (K:ℤ) := by
  have hv := (mem_sample.1 hz.domain).1 a ha
  cases a with
  | inl l => rw [Box.no_shift hz.domain,abs_zero]; positivity
  | inr l =>
    have hv' : z (.inr l) ∈ coarseSet K (A.S (r l)) := hv
    exact abs_le.2 (mem_Icc.1 (mem_product.1 (mem_product.1 hv').2).2)

theorem Base.rear_zero (hz : Base A K W r D ξ z) (a : Tag f n) (t : Bool) :
    rear A r z (a,t) 0 - A.p =
      (if t then A.p - point z a t 0 else point z a t 0 - A.p) -
        8 * depth A r a * (z a).2.2 := by
  cases a <;> cases t <;>
    simp [rear,point,place,reflect,slide,depth,layer,Box.no_shift hz.domain] <;> ring

theorem shifted_depth {w : ℕ} {m x : ℤ} (hm : |m| ≤ (K:ℤ))
    (hx : w ≤ |x|) (hx' : |x| ≤ 2*(w:ℤ)) :
    w ≤ |x - 8*w*m| ∧ |x - 8*w*m| ≤ (8*(K:ℤ)+2)*w := by
  constructor
  · by_cases he : m = 0
    · simpa [he] using hx
    · have h₀ : 1 ≤ |m| := by
        have := abs_pos.2 he
        omega
      have h₁ : 8*(w:ℤ) ≤ |8*w*m| := by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 8*w)]
        exact le_mul_of_one_le_right (by positivity) h₀
      have h₂ := abs_sub_le (8*w*m) x 0
      rw [sub_zero,sub_zero,abs_sub_comm] at h₂
      omega
  · have h₁ : |8*(w:ℤ)*m| ≤ 8*w*K := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 8*w)]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    refine (abs_sub _ _).trans ?_
    linarith

theorem Base.normal (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (ha : a ∈ D) (ho : a ∉ A.except n) (t : Bool) :
    depth A r a ≤ |rear A r z (a,t) 0 - A.p| ∧
      |rear A r z (a,t) 0 - A.p| ≤ (8*(K:ℤ)+2)*depth A r a := by
  rw [hz.rear_zero a t]
  obtain ⟨hl,hu,_⟩ := mem_front₀.1 (hz.ordinary h ha ho t)
  apply shifted_depth (hz.shift ha)
  all_goals split <;> rw [abs_eq_max_neg] <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
