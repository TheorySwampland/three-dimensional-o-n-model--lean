module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Layout

/-! A single choice of the separation factor works both for the
auxiliary dipoles in the one-far-leg estimate and for the denominator
of the final exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian
open NearLeg.Label (fee rate localSites)
open NearLeg.Mirror (tip)
open Dipole.Label (Far)

variable {ν : State} {i j M s k : ℕ} {K m : ℝ} {u v y z w : Site}

namespace Layout

private theorem member {q : Site} (hq : q ∈ [w,y,u]) : q ∈ localSites {y,z,w,v} u s := by
  rcases eq_or_ne q u with hu|hu
  · exact .inl hu
  exact .inr ⟨q, by simp at hq ⊢; tauto, .inl rfl⟩

private theorem tipped : tip s 0 y ∈ localSites {y,z,w,v} u s :=
  .inr ⟨y, by simp, .inr ⟨0, rfl⟩⟩

theorem tip_far (g : Layout j M s u v y z w) {q : Site} (hq : q ∈ [w,y,u]) :
    Far s (tip s 0 y) q := by
  refine g.location.separated tipped (member hq) ?_
  have hy : y ∈ g.location.domain.centers := by
    change y ∈ ({y,z,w,v} : Set Site)
    simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with he | he | he <;> subst q
  · have hw : w ∈ g.location.domain.centers := by
      change w ∈ ({y,z,w,v} : Set Site)
      simp
    exact (g.location.choice 0).ne hy hw
  · exact ((g.location.choice 0) y hy).2
  · exact fun he => g.avoid y (by simp) (.inr ⟨0,he.symm⟩)

theorem rightData_at (ρ : Slope) (g : Layout j M (2^k) u v y z w) (hν : IsFreeBoundaryState betaChi ν)
    (ho : OuterAt ρ ν j K) (hK : 1 ≤ K) (hk : k ≤ j) (hm : NearLeg.width ν ρ.val k ≤ m) :
    RightData ν (far (2^j)) u y w (tip (2^k) 0 y) K (A ν (2^j)) (B ν (2^j))
      (Threshold.axial ν (2^k)) m := by
  have he {q : Site} (hq : q ∈ [w,y]) : q ∈ [w,y,u] := List.mem_append_left [u] hq
  have hr {q : Site} (hq : q ∈ [w,y,u]) := g.remote q (member hq)
  refine ⟨fun t ht => ho.lower t (hr (he ht)),?_,fun t ht => ho.charge t (hr (he ht)),
    fun t ht q hq => ho.both t q (hr ht) (hr hq),?_,
    fun t ht => NearLeg.Mirror.magnetic hν (g.tip_far ht)⟩
  · intro t ht
    apply ho.upper
    rw [show [w,y,tip (2^k) 0 y] = [w,y] ++ [tip (2^k) 0 y] from rfl] at ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hr (he ht)
    · rw [List.mem_singleton.mp ht]
      exact g.remote _ tipped
  · intro t ht
    have hs : (2:ℝ)^k ≤ dist (tip (2^k) 0 y) t := by
      simpa only [Far, Nat.cast_pow, Nat.cast_two] using g.tip_far (he ht)
    exact (ho.one t (hr (he ht)) k hk _ hs).trans
      (mul_le_mul_of_nonneg_left hm
        (mul_nonneg (zero_le_one.trans hK) (A_pos hν (by positivity)).le))

theorem rightData (g : Layout j M (2^k) u v y z w) (hν : IsFreeBoundaryState betaChi ν)
    (ho : Outer ν j K) (hK : 1 ≤ K) (hk : k ≤ j) (hm : NearLeg.width ν (7/4) k ≤ m) :
    RightData ν (far (2^j)) u y w (tip (2^k) 0 y) K (A ν (2^j)) (B ν (2^j))
      (Threshold.axial ν (2^k)) m :=
  rightData_at Slope.base g hν ho.at_base hK hk hm

end Layout

/-- The drop of the axial function can be imposed at the same separation
factor as the lower bound for each list of at most three auxiliary dipoles. -/
theorem prepare_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M : ℕ, 0 < M ∧
      (∀ s : ℕ, 0 < s → 2 * K^2 * Threshold.axial ν (M*s) ≤ Threshold.axial ν s) ∧
      ∀ {j k : ℕ} {u v y z w : Site} {m : ℝ} (g : Layout j M (2^k) u v y z w),
        OuterAt ρ ν j K → k ≤ j → B ν (2^k/4) ≤ m → NearLeg.width ν ρ.val k ≤ m →
        NearLeg.Label.Estimate ν g.location.domain
          (fee ν (2^k) (far (2^j)) (K * A ν (2^j))) (rate ν (2^k)) (9*m) 3 := by
  obtain ⟨ε,hε,hε',hpad⟩ := NearLeg.Label.pad_lower hν 3
  let E := max (2 * K^2) ε⁻¹
  have hE : 0 < E := (inv_pos.mpr hε).trans_le (le_max_right _ _)
  obtain ⟨M,hM,hdrop⟩ := Qualification.fixed_axial_drop hν hE
  refine ⟨M,hM,fun s hs => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Threshold.axial_nonneg hν _)).trans (hdrop _ hs)
  intro j k u v y z w m g ho hk hb hw
  have hW := mul_nonneg (zero_le_one.trans hK) (A_pos hν (by positivity : 0 < (2:ℕ)^j)).le
  refine g.location.estimate hν hb hW (fun q hq => ho.upper q (g.remote q hq)) ?_ hε' ?_ hpad
  · intro q hq t
    have hd : (2:ℝ)^k ≤ dist (tip (2^k) t q) q := by rw [NearLeg.Mirror.tip_dist]; push_cast; rfl
    have hr := g.remote q (.inr ⟨q,hq,.inl rfl⟩)
    exact (ho.one q hr k hk _ hd).trans
      ((mul_le_mul_of_nonneg_left hw hW).trans_eq (mul_comm _ _))
  · exact (inv_mul_le_iff₀ hε).mp ((mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Threshold.axial_nonneg hν _)).trans
        (hdrop _ (by positivity)))

theorem prepare (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M : ℕ, 0 < M ∧
      (∀ s : ℕ, 0 < s → 2 * K^2 * Threshold.axial ν (M*s) ≤ Threshold.axial ν s) ∧
      ∀ {j k : ℕ} {u v y z w : Site} {m : ℝ} (g : Layout j M (2^k) u v y z w),
        Outer ν j K → k ≤ j → B ν (2^k/4) ≤ m → NearLeg.width ν (7/4) k ≤ m →
        NearLeg.Label.Estimate ν g.location.domain
          (fee ν (2^k) (far (2^j)) (K * A ν (2^j))) (rate ν (2^k)) (9*m) 3 := by
  obtain ⟨M,hM,hd,h⟩ := prepare_at Slope.base hν K hK
  exact ⟨M,hM,hd,fun g ho => h g ho.at_base⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
end
