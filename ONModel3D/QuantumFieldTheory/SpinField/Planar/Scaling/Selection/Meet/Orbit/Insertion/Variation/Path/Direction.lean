module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Direction.Definition

/-! Inserting a finite formal direction before taking the normalized
reading amounts to inserting each coefficient in the output. The common
likelihood may be restored using only the finite posterior equation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι]

private theorem regroup {E : Type*} [AddCommMonoid E] (d : ι →₀ ℕ)
    (F : (ι →₀ ℕ) → (ι →₀ ℕ) → (ι →₀ ℕ) → E) :
    (∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.1, F b.1 b.2 a.2) =
      ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.2, F a.1 b.1 b.2 := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨(p.2.1,p.2.2+p.1.2),(p.2.2,p.1.2)⟩)
    (fun p => ⟨(p.1.1+p.2.1,p.2.2),(p.1.1,p.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by rw [← add_assoc,h.2,h.1],trivial⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by rw [add_assoc,h.2,h.1],trivial⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h
    rw [h.2]
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h
    rw [h.2]
  exact fun _ _ => rfl

private theorem inserted (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) (f : regular hk)
    (v u : Row ι hk) (d : ι →₀ ℕ) :
    convolve (insertions T f v) u d =
      ∑ a ∈ antidiagonal d, convolve (fun k => T k (times f (v a.1))) u a.2 := by
  simp only [insertions,convolve]
  rw [← regroup d (fun a b c => times (T b (times f (v a))) (u c))]
  refine sum_congr rfl fun a _ => ?_
  rw [times_comm]
  change multiply (u a.2) _ = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => times_comm _ _

theorem insertions_identity (w : Density ι e) (S : Finset Site) (v : Row ι hk)
    (f : regular hk) (d : ι →₀ ℕ) :
    convolve (surface w S) (insertions (evaluation w S) f v) d =
      finite_step e S (times (convolve v w.entry d) f) := by
  rw [convolve_comm,inserted,times_comm (convolve ..)]
  change _ = finite_step e S (multiply f (convolve v w.entry d))
  rw [convolve,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  change convolve (read w S (times f (v a.1))) (surface w S) a.2 = _
  rw [convolve_comm,equation]
  change finite_step e S (times (w.entry a.2) (times f (v a.1))) =
    finite_step e S (times f (times (v a.1) (w.entry a.2)))
  rw [times_comm (w.entry a.2),times_assoc]

theorem insertions_product (e : Estimates hk) (T : (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (f : regular hk) (v : Row ι hk) (d : ι →₀ ℕ) :
    convolve (insertions T ⟨_,regular_one e⟩ v) (fun a => T a f) d =
      ∑ a ∈ antidiagonal d, convolve (fun b => T b f) (fun b => T b (v a.1)) a.2 := by
  rw [inserted]
  refine sum_congr rfl fun a _ => ?_
  rw [show times ⟨_,regular_one e⟩ (v a.1) = v a.1 from
    LinearMap.congr_fun (multiply_one e) _,convolve_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
