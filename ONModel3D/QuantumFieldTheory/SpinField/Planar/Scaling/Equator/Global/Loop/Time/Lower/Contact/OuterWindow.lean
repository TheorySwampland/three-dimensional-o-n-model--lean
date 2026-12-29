module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Collar

/-! The moving lattice disk and a bounded exterior probe fit strictly
inside the enlarged physical windows on the same mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology Classical

variable {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}
  {s r : ℝ} {R T : Set ℂ}

private theorem near_sites {N d : ℝ} {A B : Set ℂ} {o : Circle × ℂ} {i a : Sweep.Site}
    (hN : 0 < N) (ha : Window A) (hb : Window B) (h : cthickening d (closure A) ⊆ B)
    (hj : a ∈ sites o (magnify N A)) (hd : ‖position o i - position o a‖ ≤ N*d) :
    i ∈ sites o (magnify N B) := by
  obtain ⟨z,hz,hz'⟩ := (mem_sites (ha.magnify hN).bounded).mp hj
  let y := N⁻¹ • position o i
  have hy : N • y = position o i := by simp [y, hN.ne']
  refine (mem_sites (hb.magnify hN).bounded).mpr ⟨y,h ?_,hy⟩
  apply mem_cthickening_of_dist_le _ z _ _ (subset_closure hz)
  rw [dist_eq_norm]
  have he : ‖position o i - position o a‖ = N * ‖y-z‖ := by
    rw [← hy, ← hz', ← smul_sub, norm_smul, Real.norm_of_nonneg hN.le]
  exact (mul_le_mul_iff_right₀ hN).mp (he ▸ hd)

/-- A single fixed relative collar width works for both windows, for
all late scale indices and every box. -/
theorem outer_window (hx : Tendsto x U (𝓝 s)) (hR : Window R) (hT : IsOpen T)
    (hWT : Window T) (hr : exp s < r) (hRT : closure R ⊆ T)
    (hd : Disjoint (closure T) (closedBall 0 r)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in U, ∀ n,
      let N := exp (t i)
      let A := test t ω R i n
      let B := center t x ω i n
      (collar n (ω i) (N*d) A ∪ A) ⊆ test t ω T i n ∧
      (collar n (ω i) (N*d) B ∪ B) ⊆ center t (fun _ => log r) ω i n ∧
      ∀ a ∈ A, ∀ b ∈ B, 4*(N*d) ≤ ‖position (ω i) a - position (ω i) b‖ := by
  obtain ⟨δ,hδ,hδT⟩ := hR.bounded.isCompact_closure.exists_cthickening_subset_open hT hRT
  let d := min δ ((r - exp s)/8)
  have hd' : 0 < d := lt_min hδ (by linarith only [hr])
  have h₁ : d ≤ δ := min_le_left ..
  have h₂ : d ≤ (r - exp s)/8 := min_le_right ..
  have hr' : 0 < r := (exp_pos _).trans hr
  refine ⟨d,hd',?_⟩
  filter_upwards [hx.rexp.eventually_lt_const (lt_add_of_pos_right _ hd')] with i hi
  intro n
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  have hscale := mul_le_mul_of_nonneg_left
    (show exp (x i) + 4*d ≤ r by linarith only [hi,h₂,hr]) hN.le
  rw [mul_add,show N*(4*d) = 4*(N*d) by ring] at hscale
  have hWd := window_ball (0:ℂ) (N*r)
  have hWc := window_ball (0:ℂ) (N*exp (x i))
  have hNR := (hR.magnify hN).bounded
  have hNT := (hWT.magnify hN).bounded
  change collar n (ω i) (N*d) (test t ω R i n) ∪ test t ω R i n ⊆ test t ω T i n ∧
      collar n (ω i) (N*d) (center t x ω i n) ∪ center t x ω i n ⊆
        center t (fun _ => log r) ω i n ∧ _
  constructor
  · intro j hj
    rcases Finset.mem_union.mp hj with hc | hc
    · obtain ⟨_,_,a,ha,ha'⟩ := Finset.mem_filter.mp hc
      exact near_sites hN hR hWT ((cthickening_mono h₁ (closure R)).trans hδT) ha ha'
    exact sites_mono hNT (Set.image_mono (subset_closure.trans hRT)) (ω i) hc
  constructor
  · intro j hj
    have ha : ∃ b ∈ center t x ω i n, ‖position (ω i) j - position (ω i) b‖ ≤ N*d := by
      rcases Finset.mem_union.mp hj with hc | hc
      · exact (Finset.mem_filter.mp hc).2.2
      exact ⟨j,hc,by simpa only [sub_self, norm_zero] using mul_nonneg hN.le hd'.le⟩
    obtain ⟨b,hb,hb'⟩ := ha
    have hb₀ : ‖position (ω i) b‖ < N*exp (x i) := by
      simpa only [mem_ball,dist_zero_right] using (mem_sites hWc.bounded).mp hb
    have hj₀ := dist_triangle (position (ω i) j) (position (ω i) b) 0
    simp only [dist_eq_norm,sub_zero] at hj₀
    change j ∈ sites (ω i) (ball 0 (N*exp (log r)))
    rw [exp_log hr']
    apply (mem_sites hWd.bounded).mpr
    rw [mem_ball,dist_zero_right]
    linarith only [hj₀,hb₀,hb',hscale,mul_pos hN hd']
  intro a ha b hb
  obtain ⟨z,hz,hz'⟩ := (mem_sites hNR).mp ha
  have hz₀ : r < ‖z‖ := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using
      (Set.disjoint_left.mp hd (subset_closure (hRT (subset_closure hz))))
  have ha₀ : N*r < ‖position (ω i) a‖ := by
    rw [← hz', norm_smul, Real.norm_of_nonneg hN.le]
    exact mul_lt_mul_of_pos_left hz₀ hN
  have hb₀ : ‖position (ω i) b‖ < N*exp (x i) := by
    simpa only [mem_ball,dist_zero_right] using (mem_sites hWc.bounded).mp hb
  change 4*(N*d) ≤ _
  linarith only [ha₀,hb₀,hscale,norm_sub_norm_le (position (ω i) a) (position (ω i) b)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
