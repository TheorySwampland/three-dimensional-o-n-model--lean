module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Axis

/-! # Transporting the coordinate disk through quarter turns -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Critical NonGaussian QFTInfra.Foundation Harmonic

variable {t j : Fin 3} {n : ℕ} {ν : Grid.Law} {N R w : ℝ} {l : Fin n → Fin 2}

theorem start_turn (h : t ≠ j) (x : Config 2 n) (a : ℝ) :
    targets h x (a+period) = quarterAction t j (targets h x a) := by
  rw [add_comm a period]
  funext i
  rcases i with ⟨i,r⟩
  simp only [targets, quarterAction, ← Shear.rotate_add]
  change Grid.turn (plane h period) (Shear.rotate h a x i) r = _
  by_cases hr : r = t
  · rw [hr, ite_eq_right h, Equiv.swap_apply_left, turn_plane_first]
    simp [period]
  by_cases hr' : r = j
  · rw [hr', ite_eq_left rfl, Equiv.swap_apply_right, turn_plane_second]
    simp [period]
  rw [ite_eq_right hr', Equiv.swap_apply_of_ne_of_ne hr hr', Shear.turn_other h _ _ hr hr']

theorem end_turn (h : t ≠ j) (x : Config 2 n) (a : ℝ) :
    targets h x (a-period) = quarterAction j t (targets h x a) := by
  have he (b : ℝ) : targets h x b = targets h.symm x (-b) := by
    funext i
    rw [targets, targets, Shear.rotate_swap]
  rw [he (a-period), he a, show -(a-period) = -a + period by ring, start_turn]

theorem quarter_holo (t j : Fin 3) :
    Differentiable ℂ (quarterAction t j : (Fin n × Fin 3 → ℂ) → _) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i.2 = j
  · simp only [quarterAction, ite_eq_left hi]
    exact (differentiable_apply _).neg
  simp only [quarterAction, ite_eq_right hi]
  exact differentiable_apply _

theorem Fits.reindex (hν : IsFreeBoundaryState betaChi ν)
    {x : Fin n × Fin 3 → ℝ} {v : ℂ}
    (hF : Fits N R (quarterAction t j x) (samples ν R w l) v) :
    Fits N R x (samples ν R w l) v := by
  obtain ⟨g,hg,he,hb,hl⟩ := hF
  refine ⟨fun z => g (quarterAction t j z), hg.comp (quarter_holo _ _), ?_, ?_, ?_⟩
  · have h : quarterAction t j (fun i => (x i:ℂ)) = fun i => (quarterAction (K := ℝ) t j x i:ℂ) := by
      funext i
      simp only [quarterAction]
      split <;> simp
    exact (congrArg g h).trans he
  · intro z hz
    apply hb
    intro i
    have h := hz (i.1,Equiv.swap t j i.2)
    simp only [quarterAction]
    split
    · rw [Complex.ofReal_neg, neg_sub_neg, norm_sub_rev]
      exact h
    exact h
  intro p hp
  have hl' := hl (quarterAction t j p) (by
    intro i
    have h := hp (i.1,Equiv.swap t j i.2)
    simp only [quarterAction]
    split
    · rw [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]
      exact h
    exact h)
  have hs : quarterAction t j (fun i => (p i:ℂ)/R) =
      fun i => (quarterAction (K := ℤ) t j p i:ℂ)/R := by
    funext i
    simp only [quarterAction]
    split
    · rw [Int.cast_neg, neg_div]
    rfl
  rw [samples_quarter hν] at hl'
  rw [← hs] at hl'
  exact hl'

theorem Fits.quarter {h : t ≠ j} {x : Config 2 n} {v : ℂ}
    (hν : IsFreeBoundaryState betaChi ν) {a : ℝ} (k : ℤ)
    (hF : Fits N R (targets h x (a+k*period)) (samples ν R w l) v) :
    Fits N R (targets h x a) (samples ν R w l) v := by
  induction k using Int.induction_on with
  | zero => simpa using hF
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, start_turn] at hF
    exact ih (hF.reindex hν)
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, end_turn] at hF
    exact ih (hF.reindex hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
