module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.InnerWindow

/-! A positive physical gap between compact inner supports and the
complements of their moving lattice windows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

private theorem normalized_near {N δ : ℝ} (hN : 0 < N) (o : Circle × ℂ)
    {a b : Sweep.Site} {z : ℂ} (hz : N • z = position o a)
    (h : ‖position o b - position o a‖ ≤ N*δ) : dist (N⁻¹ • position o b) z ≤ δ := by
  let q := N⁻¹ • position o b
  have hq : N • q = position o b := by simp [q,hN.ne']
  have hh : ‖position o b - position o a‖ = N * dist q z := by
    rw [← hq,← hz,← smul_sub,norm_smul,Real.norm_of_nonneg hN.le,dist_eq_norm]
  exact (mul_le_mul_iff_right₀ hN).mp (hh ▸ h)

private theorem disk_compact_radius {D : Set ℂ} {s : ℝ} (hD : closure D ⊆ ball 0 (exp s)) :
    ∃ r : ℝ, r < exp s ∧ closure D ⊆ ball 0 r := by
  have hc := (isBounded_ball.subset (subset_closure.trans hD)).isCompact_closure
  rcases (closure D).eq_empty_or_nonempty with he | he
  · exact ⟨0,exp_pos _,by simp [he]⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn he continuous_norm.continuousOn
  have ho : ‖z‖ < exp s := by simpa only [mem_ball,dist_zero_right] using hD hz
  obtain ⟨r,hr,hrs⟩ := exists_between ho
  refine ⟨r,hrs,fun x hx => ?_⟩
  rw [mem_ball,dist_zero_right]
  exact (hm hx).trans_lt hr

variable {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}
  {s : ℝ} {D A B L R : Set ℂ}

/-- Near a compact support on either side, all lattice sites within one
fixed relative distance belong to the corresponding large sampled patch. -/
theorem inner_margin (hx : Tendsto x U (𝓝 s)) (hL : IsOpen L) (hR : IsOpen R)
    (hwL : Window L) (hwR : Window R)
    (hD : closure D ⊆ ball 0 (exp s)) (hA : closure A ⊆ L) (hB : closure B ⊆ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U, ∀ n,
      (∀ a ∈ test t ω B i n, ∀ b, ‖position (ω i) b - position (ω i) a‖ ≤ exp (t i)*δ →
        b ∈ test t ω R i n) ∧
      (∀ a ∈ test t ω (D ∪ A) i n, ∀ b, ‖position (ω i) b - position (ω i) a‖ ≤ exp (t i)*δ →
        b ∈ joint t x ω L i n) := by
  obtain ⟨r,hrs,hDr⟩ := disk_compact_radius hD
  obtain ⟨dD,hdD,hDD⟩ := (isBounded_ball.subset (subset_closure.trans hDr)).isCompact_closure
    |>.exists_cthickening_subset_open isOpen_ball hDr
  obtain ⟨dA,hdA,hAA⟩ := (hwL.bounded.subset (subset_closure.trans hA)).isCompact_closure
    |>.exists_cthickening_subset_open hL hA
  obtain ⟨dB,hdB,hBB⟩ := (hwR.bounded.subset (subset_closure.trans hB)).isCompact_closure
    |>.exists_cthickening_subset_open hR hB
  let δ := min dD (min dA dB)
  refine ⟨δ,lt_min hdD (lt_min hdA hdB),?_⟩
  have hδD : δ ≤ dD := min_le_left ..
  have hδA : δ ≤ dA := (min_le_right dD _).trans (min_le_left ..)
  have hδB : δ ≤ dB := (min_le_right dD _).trans (min_le_right ..)
  filter_upwards [hx.rexp.eventually_const_lt hrs] with i hi
  intro n
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  have boundedA := hwL.bounded.subset (subset_closure.trans hA)
  have boundedB := hwR.bounded.subset (subset_closure.trans hB)
  have boundedD := isBounded_ball.subset (subset_closure.trans hDr)
  have hW : Bornology.IsBounded (ball (0:ℂ) (N*exp (x i)) ∪ magnify N L) :=
    isBounded_ball.union (hwL.magnify hN).bounded
  have scaleBound (S : Set ℂ) (h : Bornology.IsBounded S) : Bornology.IsBounded (magnify N S) :=
    (show Bornology.IsBounded ((fun z : ℂ => N • z) '' S) from
      ((lipschitzWith_smul N).isBounded_image h))
  constructor
  · intro a ha b hb
    obtain ⟨z,hz,hza⟩ := (mem_sites (scaleBound B boundedB)).mp ha
    have hq := hBB (mem_cthickening_of_dist_le _ z _ _ (subset_closure hz)
      ((normalized_near hN (ω i) hza hb).trans hδB))
    exact (mem_sites (hwR.magnify hN).bounded).mpr ⟨_,hq,by simp [hN.ne']⟩
  intro a ha b hb
  obtain ⟨z,hz,hza⟩ := (mem_sites (scaleBound _ (boundedD.union boundedA))).mp ha
  apply (mem_sites hW).mpr
  let y := N⁻¹ • position (ω i) b
  have hy : N • y = position (ω i) b := by simp [y,hN.ne']
  have hnear := normalized_near hN (ω i) hza hb
  rcases hz with hz | hz
  · left
    have hy' := hDD (mem_cthickening_of_dist_le _ z _ _ (subset_closure hz) (hnear.trans hδD))
    rw [mem_ball,dist_zero_right,← hy,norm_smul,Real.norm_of_nonneg hN.le]
    have hy₀ : ‖y‖ < r := by simpa only [mem_ball,dist_zero_right] using hy'
    exact mul_lt_mul_of_pos_left (hy₀.trans hi) hN
  exact Or.inr ⟨y,hAA (mem_cthickening_of_dist_le _ z _ _ (subset_closure hz) (hnear.trans hδA)),hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
