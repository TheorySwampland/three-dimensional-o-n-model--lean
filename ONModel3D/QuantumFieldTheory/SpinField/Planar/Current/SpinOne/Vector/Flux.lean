module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Balance

/-!
# Flux through large and small spheres

The flux depends only on the enclosed insertions. It is the sum of the
fluxes through small spheres around them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress.Geometry
open OrderedPhase.Newton (Space Sphere angular)
open Current.Insertion (radialPart)
open scoped Topology ContDiff

variable {n : ℕ} {J J' : Fin 3 → Point 2 → ℝ} {x : Config 2 n} {c c' : Point 2} {r r' s t κ : ℝ}

/-- Every sufficiently narrow cap reads the flux. -/
theorem Conserved.capFlux_eq (hJ : Conserved J x) (ha : Avoids x c r) :
    ∃ w, 0 < w ∧ w < r ∧ (∀ k, w < |radius (x k - c) - r|) ∧
      ∀ θ, IsCap r w θ → capFlux J c θ = sphereFlux J c r := by
  obtain ⟨w, hw, hw', hd⟩ := ha.gap
  obtain ⟨θ₀, h₀⟩ := exists_cap ha.positive hw
  have he (v : ℝ) (hv : 0 < v) (hvw : v ≤ w) (θ : ℝ → ℝ) (hθ : IsCap r v θ) :
      capFlux J c θ = capFlux J c θ₀ := by
    let a : Fin 2 → Rim x := ![⟨c, r, v, θ, hv, hvw.trans_lt hw', fun k => hvw.trans_lt (hd k), hθ⟩,
      ⟨c, r, w, θ₀, hw, hw', hd, h₀⟩]
    have h := hJ.rims a ![1, -1] fun k => by
      rw [Fin.sum_univ_two]
      change (1 : ℝ) * (if radius (x k - c) < r then 1 else 0) +
        -1 * (if radius (x k - c) < r then 1 else 0) = 0
      ring
    simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith only [h]
  have hs := shellFlux_eq hw hw' (hJ.shell hd) he
  refine ⟨w, hw, hw', hd, fun θ hθ => ?_⟩
  rw [shellFlux, clamp_eq (by rw [sub_self, abs_zero]; exact hw.le)] at hs
  rw [he w hw le_rfl θ hθ, sphereFlux, hs, neg_neg]

private theorem separation (hx : Function.Injective x) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ j k, j ≠ k → s₀ < radius (x j - x k) := by
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → s < radius (x j - x k) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr fun j => eventually_all.mpr
      fun k => by
        by_cases h : j = k
        · exact Eventually.of_forall fun _ hn => (hn h).elim
        · filter_upwards [eventually_lt_nhds (radius_pos (sub_ne_zero.mpr (hx.ne h)))] with s hs _
          exact hs)
  obtain ⟨s, hs, h₀⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨s, h₀, hs⟩

private theorem radius_origin : radius (0 : Point 2) = 0 := by simp [radius]

/-- The small spheres have a common radius that can be decreased freely. -/
theorem Conserved.decompose (hJ : Conserved J x) (hx : Function.Injective x) (ha : Avoids x c r) :
    ∃ s₀, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ →
      sphereFlux J c r = ∑ k, if radius (x k - c) < r then sphereFlux J (x k) s else 0 := by
  obtain ⟨s₀, h₀, hs₀⟩ := separation hx
  refine ⟨s₀, h₀, fun s hs hss => ?_⟩
  have hk (k : Fin n) : Avoids x (x k) s := by
    refine ⟨hs, fun j => ?_⟩
    by_cases h : j = k
    · rw [h, sub_self, radius_origin]
      exact hs.ne
    · exact (hss.trans (hs₀ j k h)).ne'
  obtain ⟨w, hw, hw', hd, hf⟩ := hJ.capFlux_eq ha
  obtain ⟨θ, hθ⟩ := exists_cap ha.positive hw
  choose v hv hv' hdv hfv using fun k => hJ.capFlux_eq (hk k)
  choose η hη using fun k => exists_cap (r := s) hs (hv k)
  let a : Option (Fin n) → Rim x
    | none => ⟨c, r, w, θ, hw, hw', hd, hθ⟩
    | some k => ⟨x k, s, v k, η k, hv k, hv' k, hdv k, hη k⟩
  let e : Option (Fin n) → ℝ
    | none => 1
    | some k => if radius (x k - c) < r then -1 else 0
  have h := hJ.rims a e fun j => by
    rw [Fintype.sum_option, Finset.sum_eq_single j]
    · simp only [a, e, sub_self, radius_origin, hs, ite_true]
      split_ifs <;> norm_num
    · intro k _ hkj
      have hn : ¬radius (x j - x k) < s := not_lt.mpr (hss.trans (hs₀ j k (Ne.symm hkj))).le
      simp only [a, hn, ite_false, mul_zero]
    · simp
  rw [Fintype.sum_option] at h
  simp only [a, e, hf θ hθ, hfv _ _ (hη _), one_mul] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- Two spheres with the same center and the same enclosed insertions. -/
theorem Conserved.radius_free (hJ : Conserved J x) (hx : Function.Injective x)
    (ha : Avoids x c r) (ha' : Avoids x c r')
    (h : ∀ k, radius (x k - c) < r ↔ radius (x k - c) < r') :
    sphereFlux J c r = sphereFlux J c r' := by
  obtain ⟨s₁, h₁, e₁⟩ := hJ.decompose hx ha
  obtain ⟨s₂, h₂, e₂⟩ := hJ.decompose hx ha'
  have hm : 0 < min s₁ s₂ := lt_min h₁ h₂
  have hl := half_lt_self hm
  rw [e₁ _ (half_pos hm) (hl.trans_le (min_le_left _ _)),
    e₂ _ (half_pos hm) (hl.trans_le (min_le_right _ _))]
  simp only [h]

private theorem ray_radius (v : Sphere) (hr : 0 < r) : radius (r • (v : Space)).ofLp = r :=
  radius_ray v hr

/-- A similarity of the current multiplies its flux. -/
theorem sphereFlux_similar (hr : 0 < r) (ht : 0 < t)
    (h : ∀ i (u : Point 2), radius u = r → J' i (c' + u) = κ * J i (c + t • u)) :
    sphereFlux J' c' r = κ / t ^ 2 * sphereFlux J c (t * r) := by
  have he : r * angular (radialPart J' c') r =
      κ / t ^ 2 * (t * r * angular (radialPart J c) (t * r)) := by
    rw [angular, angular, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only [radialPart]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i _ (ray_radius v hr)]
    have hv : ((t * r) • (v : Space)).ofLp = t • (r • (v : Space)).ofLp := by
      rw [mul_smul]
      rfl
    rw [hv, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [sphereFlux, sphereFlux, he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
