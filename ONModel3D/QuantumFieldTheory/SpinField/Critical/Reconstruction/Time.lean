module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfContinuity
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Positive-time contraction semigroup and commuting transverse
unitaries for a common labelled reflection space. The normal need not
be normalized. This covers both coordinate and oblique planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open QFTInfra.Foundation
open scoped InnerProductSpace

structure Normal (R : Mirror) (P : Region) where
  vector : Point 2
  reflected : R vector = -vector
  admissible : ∀ t : ℝ, 0 ≤ t → Admissible P (t • vector)

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N}

def Normal.displacement (n : Normal R P) (t : ℝ) (ht : 0 ≤ t) : offsets R P :=
  ⟨t • n.vector,n.admissible t ht,by
    simpa only [map_smul,n.reflected,smul_neg,neg_neg] using n.admissible t ht⟩

theorem Normal.continuous_displacement (n : Normal R P) :
    Continuous (fun t : Set.Ici (0 : ℝ) => n.displacement t.val t.property) :=
  (continuous_subtypeVal.smul continuous_const).subtype_mk _

namespace ReflectedSpace

variable (h : ReflectedSpace M R P)

theorem translate_zero_eq : h.translate 0 = 1 :=
  ContinuousLinearMap.ext h.translate_zero

theorem translate_mul (a b : offsets R P) : h.translate a * h.translate b = h.translate (a+b) :=
  ContinuousLinearMap.ext (fun x => (h.translate_add a b x).symm)

theorem translate_commute (a b : offsets R P) : Commute (h.translate a) (h.translate b) := by
  show h.translate a * h.translate b = h.translate b * h.translate a
  rw [h.translate_mul,h.translate_mul,add_comm]

theorem translate_star (a : offsets R P) : star (h.translate a) = h.translate (h.adjointOffset a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,h.translate_adjoint]

theorem translate_unitary (a : offsets R P) (ha : R a.val = a.val) :
    h.translate a ∈ unitary (h.gram.Space →L[ℂ] h.gram.Space) := by
  have he : h.adjointOffset a + a = 0 := by
    apply Subtype.ext
    change -R a.val + a.val = 0
    rw [ha,neg_add_cancel]
  rw [Unitary.mem_iff,h.translate_star,h.translate_mul,h.translate_mul,add_comm a,he,
    h.translate_zero_eq]
  exact ⟨rfl,rfl⟩

def time (n : Normal R P) (t : ℝ) (ht : 0 ≤ t) : h.gram.Space →L[ℂ] h.gram.Space :=
  h.translate (n.displacement t ht)

theorem time_zero (n : Normal R P) : h.time n 0 le_rfl = 1 := by
  have he : n.displacement 0 le_rfl = 0 := Subtype.ext (zero_smul _ n.vector)
  rw [time,he,h.translate_zero_eq]

theorem time_add (n : Normal R P) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    h.time n (s+t) (add_nonneg hs ht) = h.time n s hs * h.time n t ht := by
  unfold time
  rw [h.translate_mul]
  exact congrArg h.translate (Subtype.ext (add_smul s t n.vector))

theorem time_selfAdjoint (n : Normal R P) (t : ℝ) (ht : 0 ≤ t) :
    IsSelfAdjoint (h.time n t ht) := by
  show star (h.translate (n.displacement t ht)) = h.translate (n.displacement t ht)
  rw [h.translate_star]
  apply congrArg h.translate
  apply Subtype.ext
  change -R (t • n.vector) = t • n.vector
  rw [map_smul,n.reflected,smul_neg,neg_neg]

theorem time_nonneg (n : Normal R P) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ h.time n t ht := by
  have ht' : 0 ≤ t/2 := by positivity
  have hx := (h.time_selfAdjoint n (t/2) ht').mul_self_nonneg
  rw [← h.time_add] at hx
  simpa only [add_halves] using hx

theorem time_norm_le (n : Normal R P) (t : ℝ) (ht : 0 ≤ t) : ‖h.time n t ht‖ ≤ 1 :=
  h.translate_norm_le _

theorem continuous_time (n : Normal R P) (x : h.gram.Space) :
    Continuous (fun t : Set.Ici (0 : ℝ) => h.time n t.val t.property x) := by
  simpa only [Function.comp_def,time] using (h.continuous_translate x).comp n.continuous_displacement

theorem continuous_time_pos (n : Normal R P) (x : h.gram.Space) :
    Continuous (fun t : Set.Ioi (0 : ℝ) => h.time n t.val (le_of_lt t.property) x) := by
  have hc : Continuous (fun t : Set.Ioi (0 : ℝ) =>
      (⟨t.val,le_of_lt t.property⟩ : Set.Ici (0 : ℝ))) :=
    continuous_subtypeVal.subtype_mk _
  simpa only [Function.comp_def] using (h.continuous_time n x).comp hc

end ReflectedSpace
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
