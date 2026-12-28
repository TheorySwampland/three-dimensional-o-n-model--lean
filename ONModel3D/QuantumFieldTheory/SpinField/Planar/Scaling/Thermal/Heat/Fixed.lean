module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! For a fixed inner radius the two inner weights can be chosen
strictly positive and independent of the outer radius. This removes
the lower cutoff on the inner radius in the dipole estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

namespace Kernel

open Critical Collision Filter Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Infrared (Dipole Cubic)

variable {H A : Dipole} {r s : Spacing} {u : Shape}

private theorem fixed_factors {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hr : r.val ≤ s.val) (hs : 2 ≤ s.val)
    (h₁ : ‖u.1.1‖ ≤ 1/16) (h₂ : ‖u.1.2‖ ≤ 1/16)
    (h₃ : 1 ≤ ‖u.2.1‖) (h₄ : 1 ≤ ‖u.2.2‖)
    (hin : b ≤ dist (r.val • u.1.1) (r.val • u.1.2))
    (hout : 1 ≤ dist (s.val • u.2.1) (s.val • u.2.2)) :
    Component.Distances (table s r u.swap) ![1,1,b,b] := by
  have cross {x y : Point 2} (hx : ‖x‖ ≤ 1/16) (hy : 1 ≤ ‖y‖) :
      1 ≤ dist (s.val • y) (r.val • x) := by
    have hm := norm_le_norm_sub_add (s.val • y) (r.val • x)
    rw [← dist_eq_norm, norm_smul, norm_smul, Real.norm_of_nonneg s.property.le,
      Real.norm_of_nonneg r.property.le] at hm
    linarith only [hm,hs,hr,mul_le_mul_of_nonneg_left hx r.property.le,
      le_mul_of_one_le_right s.property.le hy]
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact ⟨hb,hb'⟩
    · exact ⟨hb,hb'⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [table] at hij ⊢
  · exact hout
  · exact cross h₁ h₃
  · exact cross h₂ h₃
  · rw [dist_comm]; exact hout
  · exact cross h₁ h₄
  · exact cross h₂ h₄
  · rw [dist_comm]; exact hb'.trans (cross h₁ h₃)
  · rw [dist_comm]; exact hb'.trans (cross h₁ h₄)
  · exact hin
  · rw [dist_comm]; exact hb'.trans (cross h₂ h₃)
  · rw [dist_comm]; exact hb'.trans (cross h₂ h₄)
  · rw [dist_comm]; exact hin

set_option maxHeartbeats 350000 in
theorem weighted_placement {r : ℝ} (hr : 0 < r) (Δ : ℝ)
    (hH : H.Inside) (hi : Separated H) (hA : A.Outside) (ha : Separated A) :
    ∃ (N : ℕ) (w : ℝ), 0 < w ∧ ∀ᶠ s : ℝ in atTop,
      ∀ hs : 0 < s, ∀ γ : Cubic, ∀ u ∈ region (H.rotate γ) A,
      let y := table ⟨s,hs⟩ ⟨r,hr⟩ u.swap
      Function.Injective y ∧ ∀ P : FieldLaw 2,
        w * (Sign.product P (Sign.neutral 1) y / Reheat.profile P (radius (y 0 - y 1)) -
          Sign.cosine P (Sign.neutral 1) (Sign.tail y)) ∈ localClass P Δ N s := by
  obtain ⟨c,D,hc,_,ha'⟩ := ha.annulus
  obtain ⟨B,hB⟩ := inner_radius_bound
  obtain ⟨R,hR,hinner⟩ := ((eventually_ge_atTop r).and hi.inner_dist).exists
  have hR' := hr.trans_le hR
  let b := r/R
  have hb : 0 < b := div_pos hr hR'
  have hb' : b ≤ 1 := (div_le_one hR').mpr hR
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max 1 (1/c)) (max (r*B) D))
  obtain ⟨⟨hn,hc'⟩,hrb,hd⟩ := (max_lt_iff.mp hN).imp max_lt_iff.mp max_lt_iff.mp
  have hn' : 1 ≤ N := by exact_mod_cast hn.le
  refine ⟨N,(b^Δ)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop r,
    eventually_ge_atTop (1/c),eventually_ge_atTop b⁻¹] with s hs hrs hsc hsb hs' γ u hu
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
  have hin : b ≤ dist (r • u.1.1) (r • u.1.2) := by
    have hxy := hinner γ _ hu.1.1 _ hu.1.2
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hR'.le] at hxy
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
    exact (div_le_iff₀' hR').mpr (by
      rw [mul_left_comm R r]
      exact le_mul_of_one_le_right hr.le hxy)
  have hf : Component.Distances y ![1,1,b,b] :=
    fixed_factors (r := ⟨r,hr⟩) (s := ⟨s,hs'⟩) (u := u) hb hb' hrs hs h₁ h₂ h₃ h₄ hin hout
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
  have hcut : s ^ (-(N:ℝ)) ≤ b := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hs] : 1 ≤ s)
      (show -(N:ℝ) ≤ -1 from neg_le_neg hn.le)).trans ?_
    rw [Real.rpow_neg hs'.le,Real.rpow_one]
    exact (inv_le_comm₀ hs' hb).mpr hsb
  have hcut' : ∀ i : Fin 4, s ^ (-(N:ℝ)) ≤ ![1,1,b,b] i := by
    intro i
    fin_cases i
    · exact hcut.trans hb'
    · exact hcut.trans hb'
    · exact hcut
    · exact hcut
  let a : Arrangement N s := ⟨1, hn', y, ![1,1,b,b], hf, rfl, rfl, localBall,
    hcut', half _ h₃ h₃', half _ h₄ h₄', gap⟩
  refine ⟨hf.injective, fun P => ⟨a, ?_⟩⟩
  change a.response P Δ = _
  have hprod : (∏ i, Sign.tail a.d i ^ Δ) = (b^Δ)^2 := by
    change (∏ i : Fin 2, Sign.tail (n := 2) ![1,1,b,b] i ^ Δ) = _
    exact (Fin.prod_univ_two (fun i => Sign.tail (n := 2) ![1,1,b,b] i ^ Δ)).trans (sq (b^Δ)).symm
  exact congrArg (fun w => w * (Sign.product P (Sign.neutral 1) y /
    Reheat.profile P (radius (y 0 - y 1)) - Sign.cosine P (Sign.neutral 1) (Sign.tail y))) hprod

end Kernel

open Critical Collision Filter NonGaussian
open Infrared (Dipole)
open Reheat (profile)
open scoped Topology

theorem Pairing.weighted {F G : ℝ → Set ℝ} {cov : ℝ → ℝ} {c : ℝ}
    (hp : Pairing F cov) (hc : 0 < c)
    (he : ∀ᶠ s : ℝ in atTop, ∀ v ∈ F s, c * v ∈ G s) : Pairing G cov := by
  obtain ⟨K,hK,hk⟩ := hp
  refine ⟨K/c,div_pos hK hc,?_⟩
  filter_upwards [hk,he] with s hs he' B hB hb
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine hs _ (div_nonneg hB hc.le) fun v hv => (le_div_iff₀' hc).mpr ?_
  simpa only [abs_mul,abs_of_pos hc] using hb _ (he' v hv)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {ℓ : ℕ → ℕ}
    {P Q : FieldLaw 2} {η Δ : ℝ}
    {h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hT : Tendsto (Unit.T ν) atTop atTop} {ht : 0 < t}
    {hg : Reheat.Strict (profile P) η} {H A : Dipole} {r R : ℝ}

theorem DipoleTests.control_at (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    (hH : H.Inside) (hw : H.Admissible) (hi : Separated H)
    (hA : A.Outside) (ha : Separated A) (hr : 0 < r) :
    Control (Infrared.covariance P (profile P) H A r) := by
  obtain ⟨N,w,hpos,hn⟩ := Kernel.weighted_placement hr Δ hH hi hA ha
  have hd := readings_of_heated hν hS hp h hT ht.le hz hg.relative hH hi.apart hA ha hr
  have hs := smearing_of_readings (vanishing_reciprocal h.strict h.pos) hS h.heated
    hg.relative hw ha hr hd
  refine ⟨localClass P Δ,2,N,hf.hierarchy (hg := hg) hz hΔ he,
    (hs.pairing ha hg.relative hr).weighted hpos ?_⟩
  have hb := (Reheat.eventually_band hT ht.le h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hrad := Reheat.kernel_radial hν hS hp h hT ht.le hz
  filter_upwards [hn,eventually_ge_atTop r] with s hmem hrs v hv
  obtain ⟨hs',γ,u,hu,rfl⟩ := hv
  obtain ⟨hsep,hf'⟩ := hmem hs' γ u hu
  have hu' := Kernel.injective (r := ⟨r,hr⟩) (s := ⟨s,hs'⟩) hH hi.apart hA ha hrs γ u hu
  rw [Kernel.normalized_first hν hS hp (vanishing_reciprocal h.strict h.pos)
    hb h.heated hrad hg.relative hu' hsep]
  exact hf' P

/-- Both signs in the same-temperature estimate. The constant can
depend on the windows, the fixed inner radius and the positive loss. -/
theorem DipoleTests.decay (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    (hH : H.Inside) (hw : H.Admissible) (hi : Separated H)
    (hA : A.Outside) (hv : A.Admissible) (ha : Separated A) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop,
      0 ≤ Infrared.covariance P (profile P) H A r s ∧
      Infrared.covariance P (profile P) H A r s ≤ C * s ^ (-3+ε) := by
  obtain ⟨C,hC,hb⟩ := (hf.control_at (hg := hg) hz hΔ he hH hw hi hA ha hr).estimate hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with s hs hs'
  exact ⟨h.covariance_nonneg hS hT ht hw hv hr hs'
    (hg.relative.positive _ hr).le (hg.relative.positive _ hs').le,
    (le_abs_self _).trans hs⟩

/-- The same thermal tests give the dyadic bound at each fixed
positive inner radius and each fixed positive outer base. -/
theorem DipoleTests.dyadic_at (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    (hH : H.Inside) (hw : H.Admissible) (hi : Separated H)
    (hA : A.Outside) (ha : Separated A) (hr : 0 < r) (hR : 0 < R) :
    ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      Infrared.covariance P (profile P) H A r ((2:ℝ)^j * R) ≤
        C * ((2:ℝ)^j * R)^(-(47:ℝ)/16) :=
  dyadic_upper hr hR (hf.control_at (hg := hg) hz hΔ he hH hw hi hA ha hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
