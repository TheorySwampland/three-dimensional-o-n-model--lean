module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Match

/-! On the difference orientation, the pairing of equal physical
signs joins a to c and d to b. The unused list after the second
trail carries the full vacuum, as in the one-trail integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge Bridge.Orientation Bridge.Loop Bridge.Arm

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "B" => List (I × I)
local notation "Test" => List I → List I → ℝ

def pair (l : B) (a b c d : I) (F : Test) : ℝ :=
  read a c (fun t => read d b (fun u w => F t u * vac w)) l / slots l [a,b,c,d]

theorem pair_add (l : B) (a b c d : I) (F G : Test) :
    pair l a b c d (fun t u => F t u + G t u) =
      pair l a b c d F + pair l a b c d G := by
  unfold pair
  simp only [add_mul]
  have he (t : List I) :
      read d b (fun u w => F t u * vac w + G t u * vac w) = fun v =>
        read d b (fun u w => F t u * vac w) v + read d b (fun u w => G t u * vac w) v :=
    funext fun _ => read_add _ _ _ _ _
  simp only [he, read_add, add_div]

theorem pair_mul (l : B) (a b c d : I) (z : ℝ) (F : Test) :
    pair l a b c d (fun t u => z * F t u) = z * pair l a b c d F := by
  unfold pair
  have he (t : List I) :
      read d b (fun u w => z * (F t u * vac w)) = fun v =>
        z * read d b (fun u w => F t u * vac w) v :=
    funext fun _ => read_mul _ _ _ _ _
  simp only [mul_assoc,he,read_mul,mul_div_assoc]

theorem pair_mono {l : B} {a b c d : I} {F G : Test}
    (h : ∀ t u r w, Route l a c t r → Route r d b u w → F t u ≤ G t u) :
    pair l a b c d F ≤ pair l a b c d G := by
  apply div_le_div_of_nonneg_right _ (slots_positive _ _).le
  apply read_mono
  intro t r ht
  exact read_mono fun u w hu => mul_le_mul_of_nonneg_right (h t u r w ht hu) (vac_nonneg w)

theorem pair_congr {l : B} {a b c d : I} {F G : Test}
    (h : ∀ t u r w, Route l a c t r → Route r d b u w → F t u = G t u) :
    pair l a b c d F = pair l a b c d G :=
  le_antisymm (pair_mono fun t u r w ht hu => (h t u r w ht hu).le)
    (pair_mono fun t u r w ht hu => (h t u r w ht hu).ge)

theorem pair_nonneg {l : B} {a b c d : I} {F : Test}
    (h : ∀ t u r w, Route l a c t r → Route r d b u w → 0 ≤ F t u) :
    0 ≤ pair l a b c d F :=
  div_nonneg (read_nonneg fun t r ht => read_nonneg fun u w hu =>
    mul_nonneg (h t u r w ht hu) (vac_nonneg _)) (slots_positive _ _).le

@[simp] theorem pair_zero (l : B) (a b c d : I) :
    pair l a b c d (fun _ _ => 0) = 0 := by
  simpa only [zero_mul] using pair_mul l a b c d 0 (fun _ _ => 1)

private theorem four_slots (l : B) (a b c d : I) :
    slots l [a,b,c,d] * orient l (four a b c d) =
      link a c (link b d vac) l + link a d (link b c vac) l := by
  rw [← two]
  simp only [full,four,labels_cons,labels_nil,mul_one]
  rfl

theorem pair_total (l : B) (a b c d : I) :
    pair l a b c d (fun _ _ => 1) =
      (orient l (four a d b c) + orient l (four a b c d) - orient l (four a c b d)) / 2 := by
  have he : slots l [a,b,c,d] = slots l [a,d,b,c] :=
    slots_perm l ((List.perm_middle (a := d) (l₁ := [b,c]) (l₂ := [])).cons a)
  have hf : slots l [a,b,c,d] = slots l [a,c,b,d] := slots_perm l ((List.Perm.swap _ _ _).cons a)
  have h₁ := four_slots l a d b c
  have h₂ := four_slots l a b c d
  have h₃ := four_slots l a c b d
  rw [← he,link_reverse d c] at h₁
  rw [link_reverse b d,link_reverse b c] at h₂
  rw [← hf] at h₃
  simp only [pair,one_mul]
  change link a c (link d b vac) l / slots l [a,b,c,d] = _
  rw [div_eq_iff (slots_positive _ _).ne']
  linear_combination (h₃ - h₁ - h₂) / 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end
