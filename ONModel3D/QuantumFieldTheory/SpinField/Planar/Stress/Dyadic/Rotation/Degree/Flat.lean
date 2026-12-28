module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Residual

/-! # The two-coordinate growth obstruction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

variable {g : ℕ → ℝ → ℝ} {j x y : ℕ} {p N s b : ℝ}

private theorem compare_gap {a b c d u v : ℝ} (ha : a ≤ u) (hb : u ≤ b) (hc : c ≤ v) (hd : v ≤ d)
    (h : 1/7 ≤ |v-u|) : 1/7 ≤ |c-a| + |b-a| + |d-c| := by
  refine h.trans (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [hb,hc,neg_le_abs (c-a),le_abs_self (b-a),abs_nonneg (d-c)]
  · linarith only [ha,hd,le_abs_self (c-a),abs_nonneg (b-a),le_abs_self (d-c)]

theorem residual_gap (hd : Supports g N) (hs : 0 < s) (hp : 0 < p) (hu : p ≤ 7/2)
    (hx : (↑(j+(x+1)):ℝ) ≤ N)
    (hy : ∀ i ≤ y+2, height j s i ∈ Set.Icc (0:ℝ) (N^16)) :
    SlopeGap (mixed (residual g j s p)) (vert (residual g j s p)) (x,y) := by
  have hx' : (↑(j+x):ℝ) ≤ N :=
    le_trans (Nat.cast_le.mpr (by omega : j+x ≤ j+(x+1))) hx
  obtain ⟨m,h₁,h₂⟩ := bracket hd hs hp hx' hy
  obtain ⟨n,h₃,h₄⟩ := bracket hd hs hp hx hy
  have hq := slope_gap hp hu m n ((j:ℝ)+x)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc (j:ℝ)] at h₃ h₄
  exact compare_gap h₁ h₂ h₃ h₄ hq

/-- A whole doubling rectangle cannot stay in a narrow interval of
positive normalized slopes below the first allowed nonzero slope. -/
theorem no_flat (hd : Supports g N) (ho : InOrder g N)
    (hj : 1 ≤ j) (hj' : 2*(j:ℝ) ≤ N) (hb : 0 < b) (hb' : 2*b ≤ N^16)
    (hp : 0 < p) (hu : p ≤ 7/2)
    (h : ∀ k : ℕ, j ≤ k → k ≤ 2*j → ∀ t ∈ Set.Icc b (2*b),
      p * (k:ℝ) * t ≤ g k t ∧ g k t ≤ (1+rise) * p * (k:ℝ) * t) :
    False := by
  let s := b / (2*(j:ℝ))
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hs : 0 < s := by unfold s; positivity
  have hb₀ : b = s * (2*j) := (div_mul_cancel₀ b (by positivity : 2*(j:ℝ) ≠ 0)).symm
  have hi (i : ℕ) (hi : i ≤ 2*j) : height j s i ∈ Set.Icc (0:ℝ) (N^16) :=
    ⟨hb.le.trans (height_bounds hs hb₀ hi).1, (height_bounds hs hb₀ hi).2.trans hb'⟩
  have hk (x : ℕ) (hx : x ≤ j) : (↑(j+x):ℝ) ≤ N :=
    le_trans (by exact_mod_cast (show j+x ≤ 2*j by omega)) hj'
  refine grid_incompatible (residual g j s p) j hj ?_ ?_ ?_ ?_
  · intro x y hx hy
    have hv := h (j+x) (by omega) (by omega) _ (height_bounds hs hb₀ hy)
    exact residual_small hs hp hx hy hv.1 hv.2
  · exact fun y hy => residual_order ho hs hp hj' (hi y hy)
  · intro x hx y hy
    obtain ⟨_,h₁,h₂⟩ := bracket hd hs hp (hk x hx) (y := y)
      (fun i hi' => hi i (hi'.trans hy))
    exact sub_nonneg.mpr (h₁.trans h₂)
  · intro x y hx hy
    exact residual_gap hd hs hp hu (hk _ hx) (fun i hi' => hi i (hi'.trans hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
