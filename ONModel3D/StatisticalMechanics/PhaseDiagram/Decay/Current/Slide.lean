module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Tangent

/-! Simultaneous motion of the two sources along the first axis past a bond of
the slab, ward/peak.md (6). If the bond lies outside of both sources they move
as one group. -/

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

theorem smooth_const {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hr : 1 ≤ r) (a : ℝ) :
    Smooth X r K ε (fun _ => a) := by
  intro m _ hm
  obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
  have h0 : Δ_[1] (fun _ : ℕ => a) = 0 := by funext x; simp [fwdDiff]
  have h1 : Δ_[1] (0 : ℕ → ℝ) = 0 := by funext x; simp [fwdDiff]
  rw [Function.iterate_succ_apply, h0, Function.iterate_fixed h1, Pi.zero_apply, abs_zero]
  positivity

theorem cross_pair (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) (a b : Site) :
    IsLocalL2 ν.toMeasure {a, b} (cross i j a b) :=
  local_of ν (continuous_cross i j a b) fun σ ω h => by
    simp only [cross, h a (by simp), h b (by simp)]

local notation "τ" => QFTInfra.LatticeMaximalCorrelation.shift

/-- The error of the polynomial approximation at `X` steps of length `8 * T`. -/
def slip (T p X r : ℕ) : ℝ :=
  8*1*(2*X)^(3*r)*(Real.exp 1 * X * ((4*T : ℕ)/p : ℝ))^r

theorem near_group (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {c : Fin 3} (hc : 0 ≠ c)
    (hX : 1 ≤ X) (hr : 1 ≤ r) (hrX : r ≤ X) (hp : 1 ≤ p) (hD : D = 4*p)
    (hs : 3*T + 8*(X*T) ≤ 2*p) (hη : Real.exp 1 * X * ((4*T : ℕ)/p : ℝ) ≤ 1/2)
    (he : e ∈ crossing (slab T D)) (h0 : e.2 = c)
    (hg : far D 0 c = 0 ∨ (0 ≤ far D 0 c ∧ e.1 c = -(D:ℤ) - 1)) :
    Near X (4*r) (slip T p X r) (fun x => reading i j ν D e (8*T*x)) := by
  obtain ⟨hR,hσ,-⟩ := signed h
  obtain ⟨h1,h2,h3,h4⟩ := crossing_side he (by rw [h0]; exact hc.symm)
  rw [h0] at h3 h4
  let q := 4*T
  let J := current i j e.1 (target e)
  let G := cross i j 0 (far D 0)
  have hJ : IsLocalL2 ν.toMeasure {e.1, target e} J := current_local ν _ _
  have hG : IsLocalL2 ν.toMeasure {0, far D 0} G := cross_pair ν i j _ _
  have vJ : variance J ν.toMeasure ≤ 1 :=
    variance_one (continuous_current i j _ _) fun σ => abs_current_le hij _ _ σ
  have vG : variance G ν.toMeasure ≤ 1 :=
    variance_one (continuous_cross i j _ _) fun σ => abs_cross_le _ _ σ
  have hf0 : far D 0 0 = 0 := by simp [far_zero]
  have hfA : ({e.1, target e} : Set Site).Finite := Set.toFinite _
  have hfB : ({0, far D 0} : Set Site).Finite := Set.toFinite _
  let F (a b : ℕ) : ℝ := covariance J
    (τ ((a*q) • (up c hc).v) (τ ((b*q) • (down c hc).v) G)) ν.toMeasure
  have s1 (b : ℕ) : Smooth X r 1 ((q:ℕ)/p : ℝ) (fun a => F a b) := by
    have hl := hG.shift_image hR ((b*q) • (down c hc).v)
    have hv := (var_shift hR ((b*q) • (down c hc).v) hG.memLp).trans_le vG
    obtain ⟨w1,w2⟩ := down_smul c hc (b*q)
    by_cases hn : e.1 c = -(D:ℤ) - 1
    · have hf : 0 ≤ far D 0 c := hg.elim (fun h => h.ge) (fun h => h.1)
      refine smooth_up (up c hc) hR hfA (hfB.image _) hJ hl 0 hp q X r ?_ ?_ vJ hv
      · rintro x (rfl | rfl) <;> rw [up_ht] <;> omega
      · rintro _ ⟨x,(rfl | rfl),rfl⟩ <;> simp only [up_ht, Pi.add_apply, w1, w2, Pi.zero_apply]
          <;> omega
    · have hf : far D 0 c = 0 := hg.resolve_right fun h => hn h.2
      have hz := h4.resolve_right hn
      refine smooth_down (up c hc) hR hfA (hfB.image _) hJ hl (D-3*T) hp q X r ?_ ?_ vJ hv
      · rintro x (rfl | rfl) <;> rw [up_ht] <;> omega
      · have hq : (X*q : ℤ) = 4*(X*T) := by simp only [q]; push_cast; ring
        have hs' : (3*T + 8*(X*T) : ℤ) ≤ 2*p := by exact_mod_cast hs
        rintro _ ⟨x,(rfl | rfl),rfl⟩ <;> simp only [up_ht, Pi.add_apply, w1, w2, Pi.zero_apply]
          <;> rw [hq] <;> omega
  have s2 (a : ℕ) : Smooth X r 1 ((q:ℕ)/p : ℝ) (fun b => F a b) := by
    have hl := hG.shift_image hR ((a*q) • (up c hc).v)
    have hv := (var_shift hR ((a*q) • (up c hc).v) hG.memLp).trans_le vG
    obtain ⟨w1,w2⟩ := up_smul c hc (a*q)
    have hF : (fun b => F a b) = fun b => covariance J
        (τ ((b*q) • (down c hc).v) (τ ((a*q) • (up c hc).v) G)) ν.toMeasure :=
      funext fun b => by simp only [F]; rw [shift_comm]
    rw [hF]
    by_cases hn : e.1 c = -(D:ℤ) - 1
    · have hf : 0 ≤ far D 0 c := hg.elim (fun h => h.ge) (fun h => h.1)
      refine smooth_down (down c hc) hR hfA (hfB.image _) hJ hl (D-3*T) hp q X r ?_ ?_ vJ hv
      · rintro x (rfl | rfl) <;> rw [down_ht] <;> omega
      · have hq : (X*q : ℤ) = 4*(X*T) := by simp only [q]; push_cast; ring
        have hs' : (3*T + 8*(X*T) : ℤ) ≤ 2*p := by exact_mod_cast hs
        rintro _ ⟨x,(rfl | rfl),rfl⟩ <;> simp only [down_ht, Pi.add_apply, w1, w2, Pi.zero_apply]
          <;> rw [hq] <;> omega
    · have hf : far D 0 c = 0 := hg.resolve_right fun h => hn h.2
      have hz := h4.resolve_right hn
      refine smooth_up (down c hc) hR hfA (hfB.image _) hJ hl 0 hp q X r ?_ ?_ vJ hv
      · rintro x (rfl | rfl) <;> rw [down_ht] <;> omega
      · rintro _ ⟨x,(rfl | rfl),rfl⟩ <;> simp only [down_ht, Pi.add_apply, w1, w2, Pi.zero_apply]
          <;> omega
  have hε : (0:ℝ) ≤ (q:ℕ)/p := by positivity
  have hn := near_four (F := fun a b _ _ => F a b) hX hrX zero_le_one hε hη
    (fun b _ _ _ _ _ => s1 b) (fun a _ _ _ _ _ => s2 a)
    (fun _ _ _ _ _ _ => smooth_const zero_le_one hε hr _)
    (fun _ _ _ _ _ _ => smooth_const zero_le_one hε hr _)
  have hF : (fun x => reading i j ν D e (8*T*x)) = fun x => F x x := by
    funext x
    simp only [F]
    rw [shift_shift, up_down, show 2*(x*q) = 8*T*x by simp only [q]; ring]
    have cG : Continuous (τ (axis (8*T*x)) G) :=
      (continuous_cross i j _ _).comp (continuous_pi fun _ => continuous_apply _)
    rw [covariance_mean (continuous_current i j _ _) cG (current_mean h hij _ _)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have hk : far D (8*T*x) = axis (8*T*x) + far D 0 := by
      rw [far, far, ← add_assoc]
      congr 1
      simp [axis]
    simp only [hk]
    rw [mul_comm]
    congr 1
    change cross i j (axis (8*T*x)) _ σ = cross i j (axis (8*T*x) + 0) _ σ
    rw [add_zero]
  rw [hF]
  exact hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
