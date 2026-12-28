module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Pair

/-!
# Charge of every magnetic word

The coefficient of the two-spin function is the charge of each spin in
every magnetic word. No lattice identification enters. The vector can
be a difference of two currents, with coefficient zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress Stress.Insertion
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open Current.Insertion (turn exchange)
open Stress.Insertion.Radial (Word)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {J : VectorWord} {Δ q r : ℝ}
  {n : ℕ} {x : Config 2 n} {c : Point 2}

private theorem radius_origin : radius (0 : Point 2) = 0 := by simp [radius]

/-- A word outside the unit ball. -/
private def outside {y : Config 2 n} (hy : Function.Injective y) (h : ∀ k, 1 < radius (y k))
    (l : Fin n → Fin 2) : Word where
  length := n
  label := l
  point := inversion ∘ y
  distinct := Radial.inv_injective.comp hy
  nonzero k := Radial.inv_ne fun h₀ => by
    have h' := h k
    rw [h₀, radius_origin] at h'
    linarith
  inside k := by
    have h₀ : y k ≠ 0 := fun h₀ => by
      have h' := h k
      rw [h₀, radius_origin] at h'
      linarith
    rw [Function.comp_apply, Radial.inv_radius h₀]
    exact inv_lt_one_of_one_lt₀ (h k)

private theorem outside_outer {y : Config 2 n} (hy : Function.Injective y)
    (h : ∀ k, 1 < radius (y k)) (l : Fin n → Fin 2) : (outside hy h l).outer = y :=
  funext fun k => Radial.inv_twice (y k)

/-- The central spin with all other spins outside the unit ball. -/
theorem central_flux (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsVectorInsertion K Δ J)
    (hq : HasPairCharge J Δ q) (a : Fin 2) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (hr : ∀ k, 1 < radius (y k)) :
    sphereFlux (fun i u => J (n + 1) (Fin.cons a l) i u (Fin.cons 0 y)) 0 (1 / 2) =
      q * turn a * K (n + 1) (Fin.cons (Current.Insertion.flip a) l) (Fin.cons 0 y) := by
  let b := outside hy hr l
  have ho : b.outer = y := outside_outer hy hr l
  have he := reading_eq hν hS h hJ a (Current.Insertion.flip a) (q * turn a)
    (reading_pair hJ hq h.normalization a) b
  have hs := (b.scale_pos Δ).ne'
  have hc : center b = (Fin.cons 0 y : Config 2 (n + 1)) := congrArg (Fin.cons 0) ho
  have h₁ : wordCurrent J a b =
      fun i u => J (n + 1) (Fin.cons a l) i u (Fin.cons 0 y) := by
    funext i u
    exact congrArg (J (n + 1) (Fin.cons a l) i u) hc
  have h₂ : spinReading K Δ (Current.Insertion.flip a) b = (b.scale Δ)⁻¹ *
      K (n + 1) (Fin.cons (Current.Insertion.flip a) l) (Fin.cons 0 y) :=
    congrArg (fun y => (b.scale Δ)⁻¹ * K (n + 1) (Fin.cons (Current.Insertion.flip a) l) y) hc
  rw [chargeReading, h₁, h₂, mul_left_comm] at he
  exact mul_left_cancel₀ (inv_ne_zero hs) he

private theorem word_perm (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (l : Fin n → Fin 2)
    (hx : Function.Injective x) (π : Equiv.Perm (Fin n)) : K n (l ∘ π) (x ∘ π) = K n l x := by
  have he := (magneticExtension_conformal hν hS h).permutation n (.inl ∘ l) x hx π
  have h₁ := congrFun (magneticExtension_spin K n (l ∘ π)) (x ∘ π)
  have h₂ := congrFun (magneticExtension_spin K n l) x
  exact h₁.symm.trans (he.trans h₂)

/-- A small sphere around one spin of an arbitrary word. -/
theorem small_flux (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsVectorInsertion K Δ J)
    (hq : HasPairCharge J Δ q) (l : Fin n → Fin 2) (hx : Function.Injective x) (k : Fin n)
    (hr : 0 < r) (hd : ∀ j, j ≠ k → 2 * r < radius (x j - x k)) :
    sphereFlux (fun i u => J n l i u x) (x k) r = q * (turn (l k) * K n (exchange k l) x) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
    have hπ : π 0 = k := Equiv.swap_apply_left 0 k
    let t := (2 * r)⁻¹
    have ht : 0 < t := inv_pos.mpr (by positivity)
    let l' : Fin n → Fin 2 := fun j => l (π j.succ)
    let y : Config 2 n := fun j => t • (x (π j.succ) - x k)
    have hne (j : Fin n) : π j.succ ≠ k := by
      rw [← hπ]
      exact π.injective.ne (Fin.succ_ne_zero j)
    have hy : Function.Injective y := by
      intro i j he
      have h₁ := sub_left_inj.mp (smul_right_injective (Point 2) ht.ne' he)
      exact Fin.succ_injective _ (π.injective (hx h₁))
    have hy₁ (j : Fin n) : 1 < radius (y j) := by
      rw [radius_smul ht.le, ← div_eq_inv_mul, one_lt_div (by positivity)]
      exact hd _ (hne j)
    have hmove : (Fin.cons 0 y : Config 2 (n + 1)) =
        fun j => t • (x ∘ π) j + -(t • x k) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Function.comp_apply, hπ, add_neg_cancel]
      | succ j =>
        rw [Fin.cons_succ, ← sub_eq_add_neg, ← smul_sub]
        rfl
    have hlab : l ∘ π = Fin.cons (l k) l' := by
      funext j
      cases j using Fin.cases with
      | zero => rw [Function.comp_apply, hπ, Fin.cons_zero]
      | succ j => rfl
    have hav : Avoids x (x k) r := by
      refine ⟨hr, fun j => ?_⟩
      by_cases hjk : j = k
      · rw [hjk, sub_self, radius_origin]
        exact hr.ne
      · exact ((show r < 2 * r by linarith).trans (hd j hjk)).ne'
    have hs := sphereFlux_similar (J' := fun i u => J (n + 1) l i u x)
      (J := fun i u => J (n + 1) (Fin.cons (l k) l') i u (Fin.cons 0 y)) (c' := x k) (c := 0)
      (κ := t ^ (2 + ((n + 1 : ℕ) : ℝ) * Δ)) hr ht fun i u hu => ?_
    · rw [show t * r = 1 / 2 by simp only [t]; field_simp,
        central_flux hν hS h hJ hq (l k) l' hy hy₁] at hs
      rw [hs]
      have hK := (h.primary (n + 1) (exchange k l ∘ π) (x ∘ π) (hx.comp π.injective)).1 1
        (-(t • x k)) t (by simp) ht
      simp only [Matrix.one_mulVec] at hK
      rw [← hmove, word_perm h hν hS _ hx π] at hK
      have hex : exchange k l ∘ π = Fin.cons (Current.Insertion.flip (l k)) l' := by
        funext j
        cases j using Fin.cases with
        | zero => rw [Function.comp_apply, hπ, exchange, Function.update_self, Fin.cons_zero]
        | succ j => rw [Function.comp_apply, exchange, Function.update_of_ne (hne j), Fin.cons_succ]
      have hK' : K (n + 1) (Fin.cons (Current.Insertion.flip (l k)) l') (Fin.cons 0 y) =
          t ^ (-((n + 1 : ℕ) : ℝ) * Δ) * K (n + 1) (exchange k l) x :=
        (congrArg (fun m => K (n + 1) m (Fin.cons 0 y)) hex.symm).trans hK
      rw [hK', Real.rpow_add ht, Real.rpow_ofNat, neg_mul, Real.rpow_neg ht.le]
      have h₁ := (Real.rpow_pos_of_pos ht (((n + 1 : ℕ) : ℝ) * Δ)).ne'
      field_simp
    · have hin := hav.cons_injective' hx (u := x k + u) (by rw [add_sub_cancel_left, hu])
      have hin' : Function.Injective (Fin.cons (x k + u) (x ∘ π) : Config 2 (n + 2)) := by
        refine Fin.cons_injective_iff.mpr ⟨fun ⟨j, hj⟩ => ?_, hx.comp π.injective⟩
        exact (Fin.cons_injective_iff.mp hin).1 ⟨π j, hj⟩
      have hsim := hJ.similarity (n + 1) (Fin.cons (l k) l') i _ _ hin' (-(t • x k)) t ht
      rw [← hmove, smul_add, add_right_comm, add_neg_cancel, zero_add, ← hlab,
        hJ.permutation (n + 1) l i _ x hin π] at hsim
      rw [zero_add, ← hlab, hsim, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
        one_mul]

/-- The charge of any conserved vector on any magnetic word. The
coefficient is read from two spins. -/
theorem IsVectorInsertion.flux (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsVectorInsertion K Δ J)
    (hq : HasPairCharge J Δ q) (l : Fin n → Fin 2) (hx : Function.Injective x)
    (ha : Avoids x c r) :
    -(3 / r) * (∫ y in {y : Point 2 | radius y < r}, ∑ i, ((radius y)⁻¹ • y) i *
      J n l i (c + r • ((radius y)⁻¹ • y)) x) =
      q * ∑ k, if radius (x k - c) < r then turn (l k) * K n (exchange k l) x else 0 := by
  have hcons := conserved_word hJ hx l
  obtain ⟨w, hw, hw', hd⟩ := ha.gap
  have hb := (ball_flux hw hw' (hcons.shell hd)).2
  have hsf : sphereFlux (fun i u => J n l i u x) c r =
      -shellFlux (fun i u => J n l i u x) c r w r := by
    rw [sphereFlux, shellFlux, clamp_eq (by rw [sub_self, abs_zero]; exact hw.le)]
  refine hb.trans (hsf.symm.trans ?_)
  obtain ⟨s₀, h₀, hs₀⟩ := hcons.decompose hx ha
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, s < s₀ ∧ ∀ k j, j ≠ k → 2 * s < radius (x j - x k) := by
    refine eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds h₀).and
      (eventually_all.mpr fun k => eventually_all.mpr fun j => ?_))
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ hn => (hn hjk).elim
    · filter_upwards [eventually_lt_nhds (half_pos (radius_pos (sub_ne_zero.mpr
        (hx.ne hjk))))] with s hs _
      linarith
  obtain ⟨s, ⟨hs, hsep⟩, hs'⟩ := (he.and self_mem_nhdsWithin).exists
  rw [hs₀ s hs' hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact small_flux hν hS h hJ hq l hx k hs' (hsep k)
  · rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
