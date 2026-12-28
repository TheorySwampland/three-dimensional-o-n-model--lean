module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut

/-! # Directed lattice displacement and the deletion of one spectral cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation

variable {N R γ η : ℝ}

theorem integer_time (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hγη : 4 * R^(-(1/8:ℝ)) ≤ γ*η)
    {x y : ℝ} {p q : ℤ} (hxy : γ*η ≤ y-x)
    (hp : |(p:ℝ)/R-x| ≤ R^(-(1/5:ℝ))) (hq : |(q:ℝ)/R-y| ≤ R^(-(1/5:ℝ))) :
    R * R^(-(1/8:ℝ)) ≤ ((q-p:ℤ):ℝ) := by
  have hr₀ := (exp_pos _).trans_le hr
  have h : R^(-(1/8:ℝ)) ≤ (q:ℝ)/R - (p:ℝ)/R := by
    linarith only [(abs_le.mp hp).2, (abs_le.mp hq).1, hxy, hγη, disk_margin hn hr,
      show 0 < R^(-(1/5:ℝ)) by positivity]
  rw [← sub_div, le_div_iff₀' hr₀] at h
  rwa [Int.cast_sub]

theorem integer_order (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hγη : 4 * R^(-(1/8:ℝ)) ≤ γ*η) {m : ℕ} {x : Config 2 m} {t : Fin 3}
    (hx : Separated t (γ*η) x) {p : Fin m × Fin 3 → ℤ}
    (hp : ∀ i, |(p i:ℝ) / R - x i.1 i.2| ≤ R^(-(1/5:ℝ)))
    {u v : Fin m} (huv : x u t < x v t) :
    R * R^(-(1/8:ℝ)) ≤ ((p (v,t)-p (u,t):ℤ):ℝ) := by
  have hne : v ≠ u := by intro he; rw [he] at huv; exact huv.false
  have h := hx v u hne
  rw [abs_of_pos (sub_pos.mpr huv)] at h
  exact integer_time hn hr hγη h (hp (u,t)) (hp (v,t))

/-- Removing one truncation on a genuine lattice interval. -/
theorem cut_error {ν : Grid.Law} {t j k : Fin 3} {C : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Spectrum.Layer ν t H} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {D : Cone.Modes K C R} {ρ : Cone.Rep K H}
    (hc : Spectrum.Cut L j k D ρ) (hR : 0 < R)
    (v : Site) (hv : R * R^(-(1/8:ℝ)) ≤ (v t:ℝ)) :
    ‖L.step v - D.transfer ρ 0 ((v t:ℂ)/R) ((v j:ℂ)/R) ((v k:ℂ)/R)‖ ≤
      exp (-(R * R^(-(1/8:ℝ)) * R^(-(1/4:ℝ)))) := by
  have hp : 0 ≤ (v t:ℝ) := le_trans (by positivity) hv
  refine (hc.error v (by exact_mod_cast hp)).trans (exp_le_exp.mpr ?_)
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
