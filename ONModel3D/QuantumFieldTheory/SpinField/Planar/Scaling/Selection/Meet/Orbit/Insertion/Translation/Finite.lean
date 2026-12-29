module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Translation.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift

/-! # Finite coefficient identity for the normalized posterior

The common denominator cancels after differentiating its convolution
with a finite reading. The remaining coefficient is a finite sum of
connected pairs in the same observation window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Variation

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι]


private theorem triple {M : Type*} [AddCommMonoid M] (d : ι →₀ ℕ)
    (f : (ι →₀ ℕ) → (ι →₀ ℕ) → (ι →₀ ℕ) → M) :
    ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.1, f b.1 b.2 a.2 =
      ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.2, f a.1 b.1 b.2 := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨(p.2.1,p.2.2+p.1.2),(p.2.2,p.1.2)⟩)
    (fun p => ⟨(p.1.1+p.2.1,p.2.2),(p.1.1,p.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at hp ⊢
    exact ⟨by rw [← add_assoc,hp.2,hp.1],trivial⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at hp ⊢
    exact ⟨by rw [add_assoc,hp.2,hp.1],trivial⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at hp
    rw [hp.2]
  · rintro ⟨a,b⟩ hp
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at hp
    rw [hp.2]
  exact fun _ _ => rfl

private def combineRow (v : Row ι hk) (g : regular hk → Row ι hk) : Row ι hk :=
  fun d => ∑ a ∈ antidiagonal d, g (v a.1) a.2

private theorem combine_mul (v z : Row ι hk) (g : regular hk → Row ι hk) :
    convolve (combineRow v g) z = combineRow v (fun x => convolve (g x) z) := by
  funext d
  simp only [convolve,combineRow]
  rw [← triple d (fun a b c => times (g (v a) b) (z c))]
  refine sum_congr rfl fun a _ => ?_
  rw [times_comm]
  change multiply (z a.2) _ = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => times_comm _ _

private theorem mark_product (x y : Row ι hk) :
    mark (convolve x y) = convolve (mark x) y + convolve x (mark y) := by
  funext d
  simp only [mark,convolve,Pi.add_apply,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hu (c : ℝ) (f g : regular hk) : times f (c • g) = c • times f g :=
    map_smul (multiply f) _ _
  rw [hu,times_comm (_ • x a.1) (y _),hu,times_comm (y _),← add_smul,← Nat.cast_add,
    ← map_add,HasAntidiagonal.mem_antidiagonal.mp ha]


private theorem mark_numerator (w : Density ι e) (S : Finset Site) (f : regular hk)
    (v : Row ι hk) (he : mark w.entry = convolve v w.entry) :
    mark (numerator w S f) = combineRow v (fun x => numerator w S (times f x)) := by
  funext d
  change (d.degree:ℝ) • finite_step e S (times (w.entry d) f) = _
  have h : times (w.entry d) f = multiply f (w.entry d) := times_comm _ _
  rw [h,← map_smul,← map_smul]
  change finite_step e S (multiply f (mark w.entry d)) = _
  rw [he,convolve,map_sum,map_sum]
  refine sum_congr rfl fun a _ => congrArg (finite_step e S) ?_
  change times f (times _ _) = times _ (times f _)
  rw [← times_assoc,times_comm]

private theorem mark_surface (w : Density ι e) (S : Finset Site)
    (v : Row ι hk) (he : mark w.entry = convolve v w.entry) :
    mark (surface w S) = combineRow v (numerator w S) := by
  funext d
  change (d.degree:ℝ) • finite_step e S (w.entry d) = _
  rw [← map_smul]
  change finite_step e S (mark w.entry d) = _
  rw [he,convolve,map_sum]
  exact sum_congr rfl fun _ _ => congrArg (finite_step e S) (times_comm _ _)

theorem euler (e : Estimates hk) (S : Finset Site) (h : Row ι hk)
    (h₀ : h 0 = 0) (f : regular hk) (d : ι →₀ ℕ) :
    let w := boltzmann e h h₀
    (d.degree : ℝ) • read w S f d = ∑ a ∈ antidiagonal d,
      (a.1.degree : ℝ) • covariance (evaluation w S) f (h a.1) a.2 := by
  intro w
  let E (x : regular hk) := read w S x
  have he : mark w.entry = convolve (mark h) w.entry := boltzmann_mark e h h₀
  have hm := congrArg mark (equation w S f)
  rw [mark_product,mark_surface w S _ he,mark_numerator w S _ _ he] at hm
  have hu : mark (read w S f) = combineRow (mark h)
      (fun x => read w S (times f x) - convolve (read w S x) (read w S f)) := by
    apply surface_injective w S
    rw [eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans hm)]
    rw [convolve_comm (surface w S) _,combine_mul,combine_mul]
    have hz (x : regular hk) :
        convolve (read w S (times f x) - convolve (read w S x) (read w S f)) (surface w S) =
        numerator w S (times f x) - convolve (numerator w S x) (read w S f) := by
      rw [convolve_comm,convolve_sub,equation,← convolve_assoc e,equation]
    funext a
    simp only [combineRow,Pi.sub_apply,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => (congrFun (hz _) _).symm
  change mark (read w S f) d = _
  rw [hu,combineRow]
  refine sum_congr rfl fun a ha => ?_
  rw [Pi.sub_apply,convolve_comm,mark,covariance,smul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · change evaluation w S a.2 (multiply f _) = _ • evaluation w S a.2 (times f _)
    rw [map_smul,map_smul]; rfl
  simp only [convolve,smul_sum]
  refine sum_congr rfl fun z _ => ?_
  change multiply (E f z.1) (evaluation w S z.2 _) = _ • _
  rw [map_smul,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation
end
