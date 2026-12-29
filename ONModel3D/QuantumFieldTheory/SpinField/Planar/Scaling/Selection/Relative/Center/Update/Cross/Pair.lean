module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Exchange.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation

/-! Finite order contractions commute with a fixed convolution.
For lattice limits we move each multiplier to the test side of an
inner product. This needs only a sum for the combined difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [DecidableEq ι]

open scoped RealInnerProductSpace

namespace LetterFlow

def insertRow (f : (ι →₀ ℕ) → Row ι hk) : Row ι hk :=
  fun d => ∑ a ∈ antidiagonal d, f a.1 a.2

private theorem rearrange {V : Type*} [AddCommMonoid V] (d : ι →₀ ℕ)
    (f : (ι →₀ ℕ) → (ι →₀ ℕ) → (ι →₀ ℕ) → V) :
    (∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.2, f a.1 b.1 b.2) =
      ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.2, f b.1 a.1 b.2 := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨(p.2.1,p.1.1+p.2.2),(p.1.1,p.2.2)⟩)
    (fun p => ⟨(p.2.1,p.1.1+p.2.2),(p.1.1,p.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by rw [add_left_comm,h.2,h.1],trivial⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by rw [add_left_comm,h.2,h.1],trivial⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h
    rw [h.2]
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h
    rw [h.2]
  exact fun _ _ => rfl

theorem insert_left (P : Row ι hk) (f : (ι →₀ ℕ) → Row ι hk) :
    convolve P (insertRow f) = insertRow (fun a => convolve P (f a)) := by
  funext d
  simp only [insertRow,convolve]
  rw [← rearrange d (fun i j k => times (P i) (f j k))]
  exact sum_congr rfl fun _ _ => map_sum (multiply _) _ _

variable {U V W : Row ι hk} {F G H : Site → Row ι hk}

private theorem probes (w : regular hk) (h : ∀ d, HasSum (fun z => (F z d).val) (U d).val)
    (P : Row ι hk) (d : ι →₀ ℕ) :
    HasSum (fun z => ⟪w.val,(convolve P (F z) d).val⟫)
      ⟪w.val,(convolve P U d).val⟫ := by
  simp only [convolve,Submodule.coe_sum,inner_sum]
  refine hasSum_sum fun a _ => ?_
  simp_rw [times_inner]
  exact (innerSL ℝ (times (P a.1) w).val).hasSum (h a.2)

theorem cross_limit (P Q : Row ι hk)
    (hf : ∀ d, HasSum (fun z => (F z d).val) (U d).val)
    (hg : ∀ d, HasSum (fun z => (G z d).val) (V d).val)
    (hh : ∀ d, HasSum (fun z => (H z d).val) (W d).val)
    (he : ∀ z, convolve Q (F z) - convolve P (G z) = convolve (convolve P Q) (H z)) :
    convolve Q U - convolve P V = convolve (convolve P Q) W := by
  funext d
  let w := (convolve Q U - convolve P V) d - convolve (convolve P Q) W d
  have hl := (probes w hf Q d).sub (probes w hg P d)
  have hr := probes w hh (convolve P Q) d
  have ht : ⟪w.val,(convolve Q U d).val⟫ - ⟪w.val,(convolve P V d).val⟫ =
      ⟪w.val,(convolve (convolve P Q) W d).val⟫ := by
    refine hl.unique (hr.congr_fun fun z => ?_)
    rw [← inner_sub_right]
    exact congrArg (fun a : Row ι hk => ⟪w.val,(a d).val⟫) (he z)
  refine sub_eq_zero.mp (Subtype.ext (show w.val = 0 from ?_))
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  change ⟪w.val,(convolve Q U d).val - (convolve P V d).val -
    (convolve (convolve P Q) W d).val⟫ = 0
  rw [inner_sub_right,inner_sub_right,ht,sub_self]

end LetterFlow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
