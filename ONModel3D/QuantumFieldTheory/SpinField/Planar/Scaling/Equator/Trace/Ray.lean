module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

/-! A scalar primitive along a lattice ray. Its gradient differs from
the given one-form by the translated endpoint and a sum of local
solenoidal tests. This identity includes the full truncation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

def endPoint (j : Fin 3) (R : ℕ) (x : Site) := x + R • (step j + step j)

def middle (j : Fin 3) (R : ℕ) (x : Site) := endPoint j R x + step j

def primitive (F : Fin 3 → Site → ℝ) (j : Fin 3) (R : ℕ) (x : Site) : ℝ :=
  -∑ r ∈ Finset.range R, F j (middle j r x)

def error (F : Fin 3 → Site → ℝ) (j : Fin 3) (R : ℕ) (i : Fin 3) (x : Site) : ℝ :=
  ∑ r ∈ Finset.range R,
    pair (frame i j (middle j r x)) F (loop i j (middle j r x))

theorem telescope (j : Fin 3) (R : ℕ) (f : Site → ℝ) (x : Site) :
    ∑ r ∈ Finset.range R, delta j f (middle j r x) = f (endPoint j R x) - f x := by
  have he (r : ℕ) : delta j f (middle j r x) =
      f (endPoint j (r + 1) x) - f (endPoint j r x) := by
    rw [delta, middle, add_sub_cancel_right]
    simp only [endPoint, add_smul, one_smul, add_assoc]
  simp only [he]
  rw [Finset.sum_range_sub (fun r => f (endPoint j r x))]
  simp only [endPoint, zero_smul, add_zero]

theorem gradient (F : Fin 3 → Site → ℝ) (j : Fin 3) (R : ℕ) (i : Fin 3) (x : Site) :
    delta i (primitive F j R) x = F i x - F i (endPoint j R x) - error F j R i x := by
  have he : delta i (primitive F j R) x =
      -∑ r ∈ Finset.range R, delta i (F j) (middle j r x) := by
    unfold delta primitive
    rw [Finset.sum_sub_distrib]
    have ha (r : ℕ) : middle j r x + step i = middle j r (x + step i) := by
      unfold middle endPoint
      abel
    have hs (r : ℕ) : middle j r x - step i = middle j r (x - step i) := by
      unfold middle endPoint
      abel
    simp only [ha, hs]
    abel
  rw [he]
  simp only [error, curl, Finset.sum_sub_distrib, telescope]
  abel

/-- Away from the magnetic windows the solenoidal Ward test is a
homogeneous identity. Then only the endpoint has to be controlled. -/
theorem gradient_of_local (F : Fin 3 → Site → ℝ) (j : Fin 3) (R : ℕ) (i : Fin 3) (x : Site)
    (h : ∀ r < R, let y := middle j r x
      ∀ w, (∀ z, divergence w z = 0) → (∀ k z, z ∉ frame i j y → w k z = 0) →
        pair (frame i j y) F w = 0) :
    delta i (primitive F j R) x = F i x - F i (endPoint j R x) := by
  rw [gradient, error, Finset.sum_eq_zero, sub_zero]
  exact fun r hr => h r (Finset.mem_range.mp hr) _ (solenoidal _ _ _) (fun k => support _ _ k _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference
end
