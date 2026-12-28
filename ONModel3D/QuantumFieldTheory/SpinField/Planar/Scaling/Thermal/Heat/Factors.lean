module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Annulus
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! Keep the local and external pairs as four distinct slots. The
inner geometry is fixed before the annular hierarchy index is chosen.
The index is independent of the larger radius and cubic orientation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Infrared (Dipole Cubic)

variable {H A : Dipole} {r s : Spacing} {u : Shape}

private theorem factors (hr : r.val ≤ s.val) (hs : 2 ≤ s.val)
    (h₁ : ‖u.1.1‖ ≤ 1/16) (h₂ : ‖u.1.2‖ ≤ 1/16)
    (h₃ : 1 ≤ ‖u.2.1‖) (h₄ : 1 ≤ ‖u.2.2‖)
    (hin : 1 ≤ dist (r.val • u.1.1) (r.val • u.1.2))
    (hout : 1 ≤ dist (s.val • u.2.1) (s.val • u.2.2)) :
    Component.Distances (table s r u.swap) (fun _ => 1) := by
  have cross {x y : Point 2} (hx : ‖x‖ ≤ 1/16) (hy : 1 ≤ ‖y‖) :
      1 ≤ dist (s.val • y) (r.val • x) := by
    have hm := norm_le_norm_sub_add (s.val • y) (r.val • x)
    rw [← dist_eq_norm, norm_smul, norm_smul, Real.norm_of_nonneg s.property.le,
      Real.norm_of_nonneg r.property.le] at hm
    linarith only [hm,hs,hr,mul_le_mul_of_nonneg_left hx r.property.le,
      le_mul_of_one_le_right s.property.le hy]
  refine ⟨fun _ => ⟨zero_lt_one,le_rfl⟩,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [table] at hij ⊢
  · exact hout
  · exact cross h₁ h₃
  · exact cross h₂ h₃
  · rw [dist_comm]; exact hout
  · exact cross h₁ h₄
  · exact cross h₂ h₄
  · rw [dist_comm]; exact cross h₁ h₃
  · rw [dist_comm]; exact cross h₁ h₄
  · exact hin
  · rw [dist_comm]; exact cross h₂ h₃
  · rw [dist_comm]; exact cross h₂ h₄
  · rw [dist_comm]; exact hin

/-- The two-leg entry required for the actual infrared covariance. -/
theorem placement (hH : H.Inside) (hi : Separated H) (hA : A.Outside) (ha : Separated A) :
    ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r, ∃ N : ℕ, ∀ᶠ s : ℝ in atTop,
      ∀ hs : 0 < s, ∀ γ : Cubic, ∀ u ∈ region (H.rotate γ) A,
      let y := table ⟨s,hs⟩ ⟨r,hr⟩ u.swap
      Function.Injective y ∧ ∀ (P : FieldLaw 2) (Δ : ℝ),
        Sign.product P (Sign.neutral 1) y / Reheat.profile P (radius (y 0 - y 1)) -
          Sign.cosine P (Sign.neutral 1) (Sign.tail y) ∈ localClass P Δ N s := by
  obtain ⟨c,D,hc,_,ha'⟩ := ha.annulus
  obtain ⟨B,hB⟩ := inner_radius_bound
  filter_upwards [hi.inner_dist] with r hinner hr
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max 1 (1/c)) (max (r*B) D))
  obtain ⟨⟨hn,hc'⟩,hrb,hd⟩ := (max_lt_iff.mp hN).imp max_lt_iff.mp max_lt_iff.mp
  have hn' : 1 ≤ N := by exact_mod_cast hn.le
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop r,
    eventually_ge_atTop (1/c)] with s hs hrs hsc hs' γ u hu
  let y := table ⟨s,hs'⟩ ⟨r,hr⟩ u.swap
  have hr' := hH.rotate γ
  have h₁ := inner_norm _ (fun _ hx => (hr' _ hx).1) hu.1.1
  have h₂ := inner_norm _ (fun _ hx => (hr' _ hx).2) hu.1.2
  have h₃ := outer_norm _ (fun _ hx => (hA _ hx).1) hu.2.1
  have h₄ := outer_norm _ (fun _ hx => (hA _ hx).2) hu.2.2
  obtain ⟨hdist,h₃',h₄',hgap⟩ := ha' _ hu.2.1 _ hu.2.2
  have hout : 1 ≤ dist (s • u.2.1) (s • u.2.2) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs'.le, ← dist_eq_norm]
    exact ((div_le_iff₀ hc).mp hsc).trans (mul_le_mul_of_nonneg_left hdist hs'.le)
  have hf : Component.Distances y (fun _ => 1) :=
    factors (r := ⟨r,hr⟩) (s := ⟨s,hs'⟩) (u := u) hrs hs h₁ h₂ h₃ h₄
      (hinner γ _ hu.1.1 _ hu.1.2) hout
  have hp : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hc₀ : 1 / ((N:ℝ)+1) ≤ c :=
    (div_le_iff₀' hp).mpr ((div_le_iff₀ hc).mp (by linarith only [hc']))
  have half (x : Point 2) (hx : 1 ≤ ‖x‖) (hx' : radius x ≤ D) :
      radius (s • x) ∈ Icc (s/(N+1)) (s*(N+1)) := by
    rw [show radius (s • x) = s * radius x from OrderedPhase.Flat.radius_smul hs'.le _]
    exact ⟨(div_le_self hs'.le (by linarith only [hn])).trans
      (le_mul_of_one_le_right hs'.le (hx.trans (norm_le_radius x))),
      mul_le_mul_of_nonneg_left (by linarith only [hx',hd]) hs'.le⟩
  have gap : radius (y 0 - y 1) ∈ Icc (s/(N+1)) (s*(N+1)) := by
    change radius (s • u.2.1 - s • u.2.2) ∈ _
    rw [← smul_sub, show radius (s • (u.2.1 - u.2.2)) = s * radius (u.2.1 - u.2.2)
      from OrderedPhase.Flat.radius_smul hs'.le _, ← mul_one_div s]
    rw [dist_eq_norm] at hdist
    exact ⟨mul_le_mul_of_nonneg_left
      (hc₀.trans (hdist.trans (norm_le_radius _))) hs'.le,
      mul_le_mul_of_nonneg_left (by linarith only [hgap,hd]) hs'.le⟩
  have ball (x : Point 2) (hx : ‖x‖ ≤ 1/16) : radius (r • x) ≤ N+1 := by
    rw [show radius (r • x) = r * radius x from OrderedPhase.Flat.radius_smul hr.le _]
    exact (mul_le_mul_of_nonneg_left (hB x hx) hr.le).trans (by linarith only [hrb])
  have localBall : ∀ i, radius (Sign.tail (n := 2) y i) ≤ N+1 := by
    intro i
    fin_cases i
    · exact ball _ h₁
    · exact ball _ h₂
  let a : Arrangement N s := ⟨1, hn', y, fun _ => 1, hf, rfl, rfl, localBall,
    fun _ => Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hs]) (by simp),
    half _ h₃ h₃', half _ h₄ h₄', gap⟩
  refine ⟨hf.injective, fun P Δ => ⟨a, ?_⟩⟩
  change a.response P Δ = _
  simp only [Arrangement.response, a, Sign.tail, Real.one_rpow, Finset.prod_const_one, one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
