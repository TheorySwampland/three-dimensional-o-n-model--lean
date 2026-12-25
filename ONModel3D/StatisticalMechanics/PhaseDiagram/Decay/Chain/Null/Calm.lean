module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Wave
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Expand

/-! The Laplacian of a potential supported in a small ball which on one axis is away from the
points of a word: its mean with the word tends to zero uniformly near the points, item 4 of
the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric
open Tensor (point point_apply point_sub abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian compact_laplacian)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (continuous_laplacian)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L L' m : ℕ} {f φ ψ : Space → ℝ} {K : Fin m → Bool × Bool} {p : Fin m → Space} {ρ : ℝ}

theorem tsupport_laplacian (φ : Space → ℝ) : tsupport (laplacian φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx => by_contra fun h => hx (Tensor.laplacian_eq_zero h))
    (isClosed_tsupport φ)

theorem mem_box {x : Site} {n : ℕ} (h : ‖x‖ ≤ n) : x ∈ box n := by
  rw [Pressure.box_mem_iff]
  intro l
  have h1 := abs_le.mp ((coord_le x l).trans h)
  exact ⟨by exact_mod_cast h1.1,by exact_mod_cast h1.2⟩

theorem norm_site_le (hR : 0 < R) (x : Site) : ‖x‖ ≤ ‖point R x‖ * R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
  have h := abs_apply_le (point R x) l
  rwa [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR',← Int.norm_eq_abs] at h

theorem sample_box (hR : 0 < R) (h : tsupport f ⊆ ball 0 L) (h' : tsupport f ⊆ ball 0 L') :
    sample R L f = sample R L' f := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 {M : ℕ} (hM : tsupport f ⊆ ball 0 M) (x : Site) (hx : x ∉ box (M * R)) :
      f (point R x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hs => hx (mem_box ?_)
    push_cast
    exact (norm_site_le hR x).trans (mul_le_mul_of_nonneg_right
      (mem_ball_zero_iff.mp (hM hs)).le hR'.le)
  ext x
  rw [sample_apply,sample_apply]
  split_ifs with h3 h4 h4
  · rfl
  · rw [h1 h' x h4,zero_div]
  · rw [h1 h x h3,zero_div]
  · rfl

/-- The potential of the Laplacian of a window below a plane is negligible above it. -/
theorem potential_sample (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hK : Tensor.IsNewtonian i j ν fun n => n) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 L) {b : Fin 3} {c c' : ℝ} (hcc : c < c')
    (hb : ∀ x ∈ tsupport φ, x b ≤ c) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ z : Site, ‖z‖ ≤ Λ * R → c' * R ≤ z b →
      |potential i j ν (sample R L (laplacian φ)) z| ≤ ε * axial i j ν R := by
  obtain ⟨L',hL'⟩ := exists_nat_ge (max Λ (max L 1))
  have h1 : Λ ≤ L' := (le_max_left _ _).trans hL'
  have h2 : (L:ℝ) ≤ L' := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have h3 : (1:ℝ) ≤ L' := (le_max_right _ _).trans ((le_max_right _ _).trans hL')
  have hs' : tsupport φ ⊆ ball 0 L' := hs.trans (ball_subset_ball h2)
  have h4 := Tensor.row_small (k := b) (e := -1) (c := -c) (c' := -c') (Growth.profile h hij) hK
    tendsto_id hφ hc (by exact_mod_cast h3) hs' (.inr rfl)
    (fun x hx => by have := hb x hx; push_cast; linarith) (by linarith) hε
  filter_upwards [h4,eventually_ge_atTop 1] with R h4 hR z hz hzb
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have ha := (Growth.profile h hij).pos R
  have h5 := h4 z (mem_box (by
    push_cast
    exact hz.trans (mul_le_mul_of_nonneg_right h1 hR'.le))) (by push_cast; linarith)
  rw [potential,sample_box hR ((tsupport_laplacian φ).trans hs) ((tsupport_laplacian φ).trans hs'),
    sample_sum _ fun x => by rw [zero_mul]]
  have h6 : ∑ x ∈ box (L' * R), laplacian φ (point R x) / (R:ℝ) ^ 3 * charge i j 1 ν (z - x) =
      (∑ x ∈ box (L' * R), laplacian φ (point R x) * charge i j 1 ν (z - x)) / (R:ℝ) ^ 3 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h6,abs_div,abs_of_pos (pow_pos hR' 3),div_le_iff₀ (pow_pos hR' 3)]
  exact h5.trans_eq (by ring)

/-- The word of labels of the kinds `K` at the sites `x`. -/
def row (K : Fin m → Bool × Bool) (x : Fin m → Site) : List Atom :=
  List.ofFn fun l => mark ((K l).1,(K l).2,x l)

theorem mem_row {x : Fin m → Site} {a : Atom} (ha : a ∈ row K x) {y : Site} (hy : y ∈ a.region) :
    ∃ l, y = x l := by
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨l,mark_region hy⟩

theorem row_spread (hR : 0 < R) {x : Fin m → Site} (hx : ∀ l, ‖point R (x l) - p l‖ ≤ ρ)
    (hp : ∀ l l', l ≠ l' → 4 * ρ ≤ ‖p l - p l'‖) : Spread ρ (‖p‖ + ρ) 1 R (row K x) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine ⟨fun a ha => ?_,List.pairwise_ofFn.mpr fun l l' hl y hy y' hy' => ?_⟩
  · obtain ⟨l,rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨mark_weight _,fun y hy => ?_⟩
    rw [mark_region hy]
    refine (norm_site_le hR _).trans (mul_le_mul_of_nonneg_right ?_ hR'.le)
    have h1 := norm_le_norm_add_norm_sub' (point R (x l)) (p l)
    linarith [hx l,norm_le_pi_norm p l]
  · rw [mark_region hy,mark_region hy']
    have h1 := norm_point_sub hR (x l) (x l')
    have h2 : ‖p l - p l'‖ ≤ ‖point R (x l) - p l‖ + ‖point R (x l) - point R (x l')‖ +
        ‖point R (x l') - p l'‖ := by
      calc _ = ‖-(point R (x l) - p l) + (point R (x l) - point R (x l')) +
            (point R (x l') - p l')‖ := by
            congr 1
            abel
        _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg])
    have h3 : 2 * ρ ≤ ‖point R (x l) - point R (x l')‖ := by
      linarith [hx l,hx l',hp l l' hl.ne]
    nlinarith

/-- The mean of the Laplacian of `φ` with a word of labels at sites is negligible, uniformly
for sites close to the points `p`. -/
def Calm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ)
    (K : Fin m → Bool × Bool) (p : Fin m → Space) (φ : Space → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ z : ℕ × (Fin m → Space) in atTop ×ˢ 𝓝 p, ∀ (s : Bool) (x : Fin m → Site),
    (∀ l, point z.1 (x l) = z.2 l) →
      |mean i j ν z.1 ((Piece.wave s L (laplacian φ)).atom z.1 :: row K x)| ≤ η

theorem eventually_near (hρ : 0 < ρ) (p : Fin m → Space) :
    ∀ᶠ z : ℕ × (Fin m → Space) in atTop ×ˢ 𝓝 p, 0 < z.1 ∧ ∀ l, ‖z.2 l - p l‖ ≤ ρ := by
  filter_upwards [(eventually_gt_atTop 0).prod_mk (closedBall_mem_nhds p hρ)] with z hz
  refine ⟨hz.1,fun l => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist z.2 p l).trans hz.2

theorem calm_near (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hw : SlabWord i j ν)
    (hK : Tensor.IsNewtonian i j ν fun n => n) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) (hρ : 0 < ρ) {u : Space}
    (hu : tsupport φ ⊆ closedBall u ρ) {a : Fin 3} (ha : ∀ l, 4 * ρ ≤ |p l a - u a|)
    (hp : ∀ l l', l ≠ l' → 4 * ρ ≤ ‖p l - p l'‖) : Calm i j ν L K p φ := by
  intro η hη
  obtain ⟨B,hB⟩ := (compact_laplacian hc).exists_bound_of_continuous (continuous_laplacian hφ)
  obtain ⟨b,hab⟩ : ∃ b : Fin 3, a ≠ b := by
    fin_cases a
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
    · exact ⟨0,by decide⟩
  have hin (x : Space) (hx : x ∈ tsupport φ) (l : Fin 3) : |x l - u l| ≤ ρ := by
    have h1 := hu hx
    rw [mem_closedBall,dist_eq_norm] at h1
    exact (abs_apply_le (x - u) l).trans h1
  have h1 := wave_quiet h hij hw (v := fun R => sample R L (laplacian φ)) hab (c := u a)
    (d := u b + ρ) (D := L) (B := 27 * L ^ 3 * B) hρ (by
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hR' : (0:ℝ) < R := by exact_mod_cast hR
      refine ⟨weight_sample hB hL hR,fun x hx => ?_⟩
      have h2 := tsupport_laplacian φ (sample_support hx).2
      have h3 (l : Fin 3) : (x l : ℝ) = point R x l * R := by
        rw [point_apply,div_mul_cancel₀ _ hR'.ne']
      refine ⟨(norm_site_le hR x).trans (mul_le_mul_of_nonneg_right
        (mem_ball_zero_iff.mp (hs h2)).le hR'.le),?_,?_⟩
      · rw [h3,← sub_mul,abs_mul,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (hin _ h2 a) hR'.le
      · rw [h3]
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hin _ h2 b)).2]) hR'.le)
    (fun Λ ε hε => potential_sample (c := u b + ρ) h hij hK hφ hc hs (by linarith)
      (fun x hx => by linarith [(abs_le.mp (hin x hx b)).2]) Λ hε)
    m hρ le_rfl (Λ := ‖p‖ + ρ) (C := 1) hη
  filter_upwards [h1.prod_inl (𝓝 p),eventually_near hρ p] with z h2 h3 s x hx
  have h4 (l : Fin m) : ‖point z.1 (x l) - p l‖ ≤ ρ := by
    rw [hx]
    exact h3.2 l
  have hR' : (0:ℝ) < z.1 := by exact_mod_cast h3.1
  refine h2 s (row K x) (by simp [row]) (row_spread h3.1 h4 hp) fun e he y hy => ?_
  obtain ⟨l,rfl⟩ := mem_row he hy
  have h5 : ((x l a : ℤ) : ℝ) = point z.1 (x l) a * z.1 := by
    rw [point_apply,div_mul_cancel₀ _ hR'.ne']
  rw [h5,← sub_mul,abs_mul,Nat.abs_cast]
  refine mul_le_mul_of_nonneg_right ?_ hR'.le
  have h6 := (abs_apply_le (point z.1 (x l) - p l) a).trans (h4 l)
  have h7 := ha l
  have h8 := abs_sub_abs_le_abs_sub (p l a - u a) (-(point z.1 (x l) - p l) a)
  have h9 : p l a - u a - -(point z.1 (x l) - p l) a = point z.1 (x l) a - u a := by
    simp only [PiLp.sub_apply]
    ring
  rw [h9,abs_neg] at h8
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
