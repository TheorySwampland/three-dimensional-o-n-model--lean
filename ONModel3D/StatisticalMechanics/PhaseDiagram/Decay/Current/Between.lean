module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Slide

/-! The bonds of the slab between the two sources, ward/peak.md (6). Each source
is moved separately past the bond, so four face-diagonal shifts occur. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory fwdDiff
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Cut (crossing cross current continuous_cross
  continuous_current)
open QFTInfra.LatticeMaximalCorrelation

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {T D p X r : ℕ} {e : LatticeBond}

local notation "τ" => QFTInfra.LatticeMaximalCorrelation.shift

theorem spot_covariance (h : Threshold.BoundaryState β ν) (i : Fin N) (w u : Site)
    {Z : SpinConfiguration N → ℝ} (hZ : Continuous Z) :
    covariance Z (τ w (spot i u)) ν.toMeasure = ∫ σ, spot i (w+u) σ * Z σ ∂ν.toMeasure := by
  rw [covariance_comm]
  exact covariance_mean (continuous_spot i (w+u)) hZ (spot_mean h i _)

theorem near_between (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hX : 1 ≤ X) (hrX : r ≤ X) (hp : 1 ≤ p) (hD : D = 4*p)
    (hs : 3*T + 8*(X*T) ≤ 2*p) (hη : Real.exp 1 * X * ((4*T : ℕ)/p : ℝ) ≤ 1/2)
    (he : e ∈ crossing (slab T D)) (h0 : e.2 = 1) (hz : e.1 1 = D) :
    Near X (4*r) (slip T p X r) (fun x => reading i j ν D e (8*T*x)) := by
  obtain ⟨hR,hσ,-⟩ := signed h
  obtain ⟨h1,h2,h3,-⟩ := crossing_side he (by rw [h0]; decide)
  rw [h0] at h3
  have hc : (0 : Fin 3) ≠ 1 := by decide
  let q := 4*T
  let J := current i j e.1 (target e)
  have cJ : Continuous J := continuous_current i j _ _
  let P := (up 1 hc).v
  let Q := (down 1 hc).v
  have hf0 : far D 0 0 = 0 := by simp [far_zero]
  have hf1 : far D 0 1 = 4*D := far_one
  have hq : (X*q : ℤ) = 4*(X*T) := by simp only [q]; push_cast; ring
  have hs' : (3*T + 8*(X*T) : ℤ) ≤ 2*p := by exact_mod_cast hs
  let Z (k : Fin N) (y : Site) (σ : SpinConfiguration N) : ℝ := spot k y σ * J σ
  have cZ (k y) : Continuous (Z k y) := (continuous_spot k y).mul cJ
  have lZ (k y) : IsLocalL2 ν.toMeasure {y, e.1, target e} (Z k y) :=
    local_of ν (cZ k y) fun σ ω h => by
      simp only [Z, J, spot, current, cross, h y (by simp), h e.1 (by simp),
        h (target e) (by simp)]
  have vZ (k y) : variance (Z k y) ν.toMeasure ≤ 1 := variance_one (cZ k y) fun σ => by
    simp only [Z]
    rw [abs_mul]
    exact mul_le_unit (abs_coord_le _ _) (abs_nonneg _) (abs_current_le hij _ _ σ)
  have lS (k : Fin N) (y : Site) : IsLocalL2 ν.toMeasure {y} (spot k y) :=
    local_of ν (continuous_spot k y) fun σ ω h => by simp only [spot, h y rfl]
  have vS (k : Fin N) (y : Site) : variance (spot k y) ν.toMeasure ≤ 1 :=
    variance_one (continuous_spot k y) fun σ => abs_coord_le _ _
  have fZ (y : Site) : ({y, e.1, target e} : Set Site).Finite := Set.toFinite _
  let F (a b c d : ℕ) : ℝ := ∫ σ, spot i ((a*q) • P + (b*q) • Q) σ *
    Z j ((c*q) • P + ((d*q) • Q + far D 0)) σ ∂ν.toMeasure
  have bX {a : ℕ} (ha : a ≤ X) : (a*q : ℤ) ≤ X*q := by exact_mod_cast Nat.mul_le_mul_right q ha
  have b0 (a : ℕ) : (0:ℤ) ≤ a*q := by positivity
  have u1 (a : ℕ) := up_smul 1 hc (a*q)
  have u2 (a : ℕ) := down_smul 1 hc (a*q)
  have hε : (0:ℝ) ≤ (q:ℕ)/p := by positivity
  have hn := near_four (F := F) hX hrX zero_le_one hε hη ?_ ?_ ?_ ?_
  · have hF : (fun x => reading i j ν D e (8*T*x)) = fun x => F x x x x := by
      funext x
      simp only [F]
      rw [← add_assoc, up_down, show 2*(x*q) = 8*T*x by simp only [q]; ring]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      have hk : far D (8*T*x) = axis (8*T*x) + far D 0 := by
        rw [far, far, ← add_assoc]
        congr 1
        simp [axis]
      simp only [Z, hk, cross, spot, J]
      ring
    rw [hF]
    exact hn
  · intro b hb c hc' d hd
    have hF : (fun a => F a b c d) = fun a => covariance
        (Z j ((c*q) • P + ((d*q) • Q + far D 0)))
        (τ ((a*q) • P) (spot i ((b*q) • Q))) ν.toMeasure :=
      funext fun a => (spot_covariance h i _ _ (cZ _ _)).symm
    rw [hF]
    refine smooth_down (up 1 hc) hR (fZ _) (Set.finite_singleton _) (lZ _ _) (lS _ _)
      (D-3*T) hp q X r ?_ ?_ (vZ _ _) (vS _ _)
    · have := b0 c
      rintro x (rfl | rfl | rfl)
      · rw [up_ht]
        simp only [Pi.add_apply, P, Q, (u1 c).1, (u1 c).2, (u2 d).1, (u2 d).2, hf0, hf1]
        push_cast; omega
      · rw [up_ht]; omega
      · rw [up_ht]; omega
    · rintro x rfl
      simp only [up_ht, Q, (u2 b).1, (u2 b).2]
      rw [hq]; omega
  · intro a ha c hc' d hd
    have hF : (fun b => F a b c d) = fun b => covariance
        (Z j ((c*q) • P + ((d*q) • Q + far D 0)))
        (τ ((b*q) • Q) (spot i ((a*q) • P))) ν.toMeasure :=
      funext fun b => by
        rw [spot_covariance h i _ _ (cZ _ _)]
        simp only [F]
        rw [add_comm ((b*q) • Q)]
    rw [hF]
    refine smooth_up (down 1 hc) hR (fZ _) (Set.finite_singleton _) (lZ _ _) (lS _ _)
      0 hp q X r ?_ ?_ (vZ _ _) (vS _ _)
    · have := bX hd
      rintro x (rfl | rfl | rfl)
      · rw [down_ht]
        simp only [Pi.add_apply, P, Q, (u1 c).1, (u1 c).2, (u2 d).1, (u2 d).2, hf0, hf1]
        push_cast; omega
      · rw [down_ht]; omega
      · rw [down_ht]; omega
    · rintro x rfl
      simp only [down_ht, P, (u1 a).1, (u1 a).2]
      omega
  · intro a ha b hb d hd
    let Y (σ : SpinConfiguration N) : ℝ := Z i ((a*q) • P + (b*q) • Q) σ
    have hF : (fun c => F a b c d) = fun c => covariance Y
        (τ ((c*q) • P) (spot j ((d*q) • Q + far D 0))) ν.toMeasure :=
      funext fun c => by
        rw [spot_covariance h j _ _ (cZ _ _)]
        refine integral_congr_ae (.of_forall fun σ => ?_)
        simp only [Z]
        ring
    rw [hF]
    refine smooth_up (up 1 hc) hR (fZ _) (Set.finite_singleton _) (lZ _ _) (lS _ _)
      (4*D) hp q X r ?_ ?_ (vZ _ _) (vS _ _)
    · have := bX ha
      rintro x (rfl | rfl | rfl)
      · rw [up_ht]
        simp only [Pi.add_apply, P, Q, (u1 a).1, (u1 a).2, (u2 b).1, (u2 b).2]
        push_cast; omega
      · rw [up_ht]; omega
      · rw [up_ht]; omega
    · rintro x rfl
      simp only [up_ht, Pi.add_apply, Q, (u2 d).1, (u2 d).2, hf0, hf1]
      omega
  · intro a ha b hb c hc'
    let Y (σ : SpinConfiguration N) : ℝ := Z i ((a*q) • P + (b*q) • Q) σ
    have hF : (fun d => F a b c d) = fun d => covariance Y
        (τ ((d*q) • Q) (spot j ((c*q) • P + far D 0))) ν.toMeasure :=
      funext fun d => by
        rw [spot_covariance h j _ _ (cZ _ _), add_left_comm]
        refine integral_congr_ae (.of_forall fun σ => ?_)
        simp only [Z]
        ring
    rw [hF]
    refine smooth_down (down 1 hc) hR (fZ _) (Set.finite_singleton _) (lZ _ _) (lS _ _)
      (-D-1-3*T) hp q X r ?_ ?_ (vZ _ _) (vS _ _)
    · have := b0 b
      rintro x (rfl | rfl | rfl)
      · rw [down_ht]
        simp only [Pi.add_apply, P, Q, (u1 a).1, (u1 a).2, (u2 b).1, (u2 b).2]
        push_cast; omega
      · rw [down_ht]; omega
      · rw [down_ht]; omega
    · rintro x rfl
      simp only [down_ht, Pi.add_apply, P, (u1 c).1, (u1 c).2, hf0, hf1]
      rw [hq]; omega

/-- Every bond along the slab. -/
theorem near_side (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hX : 1 ≤ X) (hr : 1 ≤ r) (hrX : r ≤ X) (hp : 1 ≤ p) (hD : D = 4*p)
    (hs : 3*T + 8*(X*T) ≤ 2*p) (hη : Real.exp 1 * X * ((4*T : ℕ)/p : ℝ) ≤ 1/2)
    (he : e ∈ crossing (slab T D)) (h0 : e.2 ≠ 0) :
    Near X (4*r) (slip T p X r) (fun x => reading i j ν D e (8*T*x)) := by
  by_cases h1 : e.2 = 1
  · obtain ⟨-,-,-,h4⟩ := crossing_side he h0
    rw [h1] at h4
    rcases h4 with h4 | h4
    · exact near_between h hij hX hrX hp hD hs hη he h1 h4
    · exact near_group h hij (by decide) hX hr hrX hp hD hs hη he h1
        (.inr ⟨by rw [far_one]; positivity,h4⟩)
  · have h2 : e.2 = 2 := by omega
    exact near_group h hij (by decide) hX hr hrX hp hD hs hη he h2
      (.inl (by simp [far, axis]))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
