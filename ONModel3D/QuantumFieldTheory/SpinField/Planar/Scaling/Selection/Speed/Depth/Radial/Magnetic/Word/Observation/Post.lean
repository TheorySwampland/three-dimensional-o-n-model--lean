module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Column

/-! A common postprocessing contracts the full signed discrepancy, even when its input and output cylinders differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)

variable [MeasurableSingletonClass A]

theorem post [Nonempty A] (hc : Consistent U) (h : Post G F) :
    tested U s i p x k F ≤ tested U s i p x k G := by
  obtain ⟨L,hL⟩ := h
  let V := S ∪ T
  have hs : S ⊆ V := subset_union_left
  have ht : T ⊆ V := subset_union_right
  have he (y : ↥V → A) (a : I) :
      F.mass (project hs y) a = ∑ b, G.mass (project ht y) b * L.mass b a := by
    let z : Site → A := fun v => if h : v ∈ V then y ⟨v,h⟩ else Classical.arbitrary A
    have h₁ : project hs y = fun v => z v.val := by
      funext v
      rw [show z v.val = _ from dite_eq_left (hs v.property)]
      rfl
    have h₂ : project ht y = fun v => z v.val := by
      funext v
      rw [show z v.val = _ from dite_eq_left (ht v.property)]
      rfl
    rw [h₁,h₂,hL]
  rw [expanded,expanded]
  simp_rw [fun a => lift (p := p) (k := k) (x := x) (s := s) (i := i) hc hs (fun y => F.mass y a),
    fun b => lift (p := p) (k := k) (x := x) (s := s) (i := i) hc ht (fun y => G.mass y b)]
  let E b := ∑ y, G.mass (project ht y) b * column U s i p x k V y
  have hh (a : I) :
      (∑ y, F.mass (project hs y) a * column U s i p x k V y) = ∑ b, E b * L.mass b a := by
    simp only [he,E,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..
  simp_rw [hh]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  simp only [abs_mul,abs_of_nonneg (L.nonneg ..),← mul_sum,L.one,mul_one]
  exact le_rfl

omit [MeasurableSingletonClass A] in
theorem bounded (h : ∀ f : (↥S → A) → ℝ, (∀ y, |f y| ≤ 1) →
    |∑ y, f y * column U s i p x k S y| ≤ ε) (F : Kernel (↥S → A) I) :
    tested U s i p x k F ≤ ε := by
  let E a := ∑ y, F.mass y a * column U s i p x k S y
  let g a := if 0 ≤ E a then (1:ℝ) else -1
  have hm (a) : |E a| = g a * E a := by
    unfold g
    split
    · next h => rw [abs_of_nonneg h,one_mul]
    · next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  rw [expanded]
  change ∑ a, |E a| ≤ ε
  simp_rw [hm]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans
    (h (Latent.average F g) (Latent.average_bound F (fun y => by unfold g; split <;> simp))))
  simp only [E,Latent.average,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
