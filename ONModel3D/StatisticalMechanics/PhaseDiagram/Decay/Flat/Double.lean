module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk

/-! The box sum itself grows by the factor four along radii with vanishing
one-step loss. The part near the origin is controlled by the field limit, the
rest by the Newton kernel at a site and at its double, large-charge/exponent.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Tensor (point)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {m : ℕ → ℕ} {c : ℝ}

/-- The site `2 y + e`. -/
def refine (p : Site × (Fin 3 → Fin 2)) : Site := fun k => 2 * p.1 k + ((p.2 k : ℕ) : ℤ)

theorem refine_injective : Function.Injective refine := by
  rintro ⟨y,e⟩ ⟨y',e'⟩ h
  have hk (k : Fin 3) : y k = y' k ∧ (e k : ℕ) = e' k := by
    have := congrFun h k
    simp only [refine] at this
    have h1 := (e k).isLt
    have h2 := (e' k).isLt
    omega
  exact Prod.ext (funext fun k => (hk k).1) (funext fun k => Fin.ext (hk k).2)

theorem susceptibility_double (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {R A : ℕ} {κ : ℝ}
    (hR : 1 ≤ R) (hA : A ≤ R - 1) (h : ∀ y ∈ box (R-1) \ box A, ∀ e, κ * spinTwoPoint ν y ≤
      spinTwoPoint ν (refine (y,e))) :
    8 * κ * (susceptibility ν (R-1) - susceptibility ν A) ≤ susceptibility ν (2*R) := by
  classical
  have hsub : box A ⊆ box (R-1) := fun x hx =>
    Product.mem_box.mpr ((Product.mem_box.mp hx).trans hA)
  have h1 : susceptibility ν (R-1) - susceptibility ν A =
      ∑ y ∈ box (R-1) \ box A, spinTwoPoint ν y := by
    rw [susceptibility, susceptibility, ← Finset.sum_sdiff hsub]
    ring
  have h2 : 8 * κ * ∑ y ∈ box (R-1) \ box A, spinTwoPoint ν y =
      ∑ p ∈ (box (R-1) \ box A) ×ˢ (Finset.univ : Finset (Fin 3 → Fin 2)),
        κ * spinTwoPoint ν p.1 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, h2]
  refine Finset.sum_le_sum_of_injOn refine (refine_injective.injOn) (fun x hx => ?_)
    (fun p hp => ?_) fun x _ _ => hg x
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hp1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1).1
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
    have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp1 k)
    have h3 := (p.2 k).isLt
    simp only [refine]
    omega
  · exact h p.1 (Finset.mem_product.mp hp).1 p.2

/-- One layer carries a small part of the box sum. -/
theorem layer_le (hi : Mesh.Input ν) {R : ℕ} (hR : 0 < R) :
    susceptibility ν R - susceptibility ν (R-1) ≤
      26 * pointDecayConstant * susceptibility ν R / R := by
  classical
  have hg := hi.positive.twoPoint_nonneg
  have hsub : box (R-1) ⊆ box R := fun x hx =>
    Product.mem_box.mpr ((Product.mem_box.mp hx).trans (Nat.sub_le _ _))
  have hR0 : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hR1 : (1:ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have h1 : susceptibility ν R - susceptibility ν (R-1) =
      ∑ y ∈ box R \ box (R-1), spinTwoPoint ν y := by
    rw [susceptibility, susceptibility, ← Finset.sum_sdiff hsub]
    ring
  rw [h1]
  have hdist (y : Site) (hy : y ∈ box R \ box (R-1)) : (R:ℝ) ≤ dist y 0 := by
    have h2 := (Finset.mem_sdiff.mp hy).2
    rw [box, Fintype.mem_piFinset] at h2
    push Not at h2
    obtain ⟨k,hk⟩ := h2
    rw [Finset.mem_Icc, ← abs_le, not_le] at hk
    have h3 := dist_le_pi_dist y 0 k
    rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero] at h3
    refine le_trans ?_ h3
    have h4 : (R:ℤ) ≤ |y k| := by omega
    exact_mod_cast h4
  refine (Finset.sum_le_card_nsmul _ _ _ fun y hy =>
    spinTwoPoint_decay hi.reflected hi.symmetric hg hR (hdist y hy)).trans ?_
  have hcard : ((box R \ box (R-1)).card : ℝ) ≤ 26 * (R:ℝ)^2 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      Product.card_box, Product.card_box]
    push_cast [Nat.cast_sub hR]
    nlinarith
  have hX := (susceptibility_pos hg R).le
  have hC := pointDecayConstant_pos.le
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  field_simp

/-- The box sum near the origin is quadratically small along the field limit. -/
theorem small_box (hi : Mesh.Input ν) (hm : Tendsto m atTop atTop)
    (hl : HasFieldLimit atTop (fun k => ν.map
      (latticeField (varianceUnit ν hi.positive.twoPoint_nonneg) (mesh (m k)))) μ)
    (hn : ∀ (b : SpinSpace N) (u v : RealTest), HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (OrderedPhase.directionTest b u) * ω (OrderedPhase.directionTest b v) ∂μ.toMeasure) =
        ‖b‖^2 * (c * newtonPair u v)) (hd : IsNondegenerate μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, ∀ᶠ n in atTop, p ≤ m n ∧
      susceptibility ν (2^(m n - p)) ≤ K * ((4:ℝ)^p)⁻¹ * susceptibility ν (2^(m n)) := by
  have hg := hi.positive.twoPoint_nonneg
  have hNp : (0:ℝ) < N := by exact_mod_cast N.pos
  have hF := isLatticeField (N := N) (varianceUnit ν hg)
  let i : Fin N := ⟨0,N.pos⟩
  have hsingle (u : RealTest) (hu : HasCompactSupport (⇑u)) :
      (∫ ω, ω (componentTest i u) ^ 2 ∂μ.toMeasure) = c * newtonPair u u := by
    have h := hn (EuclideanSpace.single i 1) u u hu hu
    rw [show ‖(EuclideanSpace.single i 1 : SpinSpace N)‖ = 1 by simp, one_pow, one_mul] at h
    rw [← h]
    exact integral_congr_ae (.of_forall fun ω => sq _)
  let q := c * newtonPair plateau plateau
  have hq : 0 < q := by
    have := hd.2 i plateau plateau_ne_zero
    rwa [hsingle _ plateauBump.hasCompactSupport] at this
  refine ⟨2*N*q,by positivity,fun p => ?_⟩
  have hr : (0:ℝ) < ((2:ℝ)^p)⁻¹ := by positivity
  let u := spot 0 hr
  have hlim := hF.power_tendsto hl (componentTest i u) 2
  have hval : c * newtonPair u u = (((2:ℝ)^p)⁻¹)^5 * q := by
    simp only [u, spot, q]
    rw [OrderedPhase.Flat.newtonPair_scaledWindow]
    ring
  rw [hsingle u (spot_compact _ hr), hval] at hlim
  have hlt : (((2:ℝ)^p)⁻¹)^5 * q < 2 * ((((2:ℝ)^p)⁻¹)^5 * q) := by
    have : 0 < (((2:ℝ)^p)⁻¹)^5 * q := by positivity
    linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), hm.eventually_ge_atTop p] with n hn1 hpn
  refine ⟨hpn,?_⟩
  let R : ℝ := (2:ℝ)^(m n)
  have hR : 0 < R := by positivity
  have hsplit : (2:ℝ)^(m n - p) = R * ((2:ℝ)^p)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel hpn]
  have hone (z : Site) (hz : dist z 0 ≤ 2 * (2:ℝ)^(m n - p)) :
      u (latticePoint (mesh (m n)).val z) = 1 := by
    simp only [u]
    rw [spot, OrderedPhase.Flat.scaledWindow_apply, sub_zero, plateau_one]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_inv,
      norm_latticePoint (mesh (m n)).property.le, mesh_val]
    rw [hsplit] at hz
    change _ * (R⁻¹ * _) ≤ 2
    calc (2:ℝ)^p * (R⁻¹ * dist z 0) ≤ 2^p * (R⁻¹ * (2 * (R * ((2:ℝ)^p)⁻¹))) := by gcongr
      _ = 2 := by field_simp
  have hbox (z : Site) (hz : z ∈ box (2^(m n - p))) : dist z 0 ≤ (2:ℝ)^(m n - p) := by
    simpa using box_dist_le hz
  have h := pair_lower_of_plateau hi.symmetric hi.reflected.stationary hF (mesh (m n)) i u u
    (spot_nonneg 0 hr) (spot_nonneg 0 hr) (box (2^(m n - p))) (box (2^(m n - p)))
    fun x hx d hd' => by
      have hx1 := hbox x hx
      have hd1 := hbox d hd'
      have hpos : (0:ℝ) < 2^(m n - p) := by positivity
      rw [hone x (by linarith), hone (x+d) (by
        have := dist_add_add_le x d 0 0
        rw [add_zero] at this
        linarith), one_mul]
  simp only [← sq] at h
  have h1 := h.trans hn1.le
  change _ * (_ * susceptibility ν (2^(m n - p))) / (N:ℝ) ≤ _ at h1
  have hX := susceptibility_pos hg (2^(m n))
  have hX' := (susceptibility_pos hg (2^(m n - p))).le
  have hA := amplitude_sq_mul hg (ν := ν) (n := 2^(m n)) (by positivity)
  have hcard : ((2:ℝ)^(m n - p))^3 ≤ ((box (2^(m n - p))).card : ℝ) := by
    exact_mod_cast cube_le_card_box (2^(m n - p))
  rw [meshRadius_mesh, div_le_iff₀ hNp] at h1
  have h2 : Critical.amplitude ν (2^(m n))^2 * (((2:ℝ)^(m n - p))^3 * susceptibility ν (2^(m n - p))) ≤
      2 * ((((2:ℝ)^p)⁻¹)^5 * q) * N :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hX') (sq_nonneg _)) h1
  have h3 := mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ (((2^(m n) : ℕ) : ℝ)^3 * susceptibility ν (2^(m n))) * ((2:ℝ)^p)^3 / R^3)
  have h4 : ((4:ℝ)^p)⁻¹ = (((2:ℝ)^p)⁻¹)^2 := by
    rw [inv_pow, ← pow_mul, mul_comm p 2, pow_mul]
    norm_num
  calc susceptibility ν (2^(m n - p))
      = (Critical.amplitude ν (2^(m n))^2 * (((2^(m n) : ℕ) : ℝ)^3 * susceptibility ν (2^(m n)))) *
          susceptibility ν (2^(m n - p)) := by rw [hA, one_mul]
    _ = Critical.amplitude ν (2^(m n))^2 * (((2:ℝ)^(m n - p))^3 * susceptibility ν (2^(m n - p))) *
          ((((2^(m n) : ℕ) : ℝ)^3 * susceptibility ν (2^(m n))) * ((2:ℝ)^p)^3 / R^3) := by
        rw [hsplit]
        field_simp
    _ ≤ _ := h3
    _ = _ := by
        rw [h4]
        simp only [R]
        push_cast
        field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
