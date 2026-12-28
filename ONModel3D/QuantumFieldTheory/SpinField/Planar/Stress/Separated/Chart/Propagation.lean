module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Untied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Untie

/-!
# Propagation across a tied coordinate projection

The inductive estimates hold on a compact segment displaced through a
strict diagonal gap. Uniformize on a closed neighborhood of the segment
and extrapolate back to the original center along that direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology


variable {n : ℕ} {a : Spacing} {F : (Fin n → Site) → ℝ} {x D : Fin n → Site}
    {R M t : ℝ}

private theorem sample_disk {z : Coord n → ℂ}
    (hd : CutDisk a F (x + displacement a z) D (2 * R) M)
    (hR : 0 < R) (ht : 0 < t) (ht' : 2 * t < 2 * R) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (2 * R)) ∧
      (∀ w ∈ ball 0 (2 * R), ‖H w‖ ≤ M) ∧ H 0 = sample a F x z ∧
      ∀ p : ℤ, (p : ℝ) * a.val ∈ Set.Icc (t / 2) (2 * t) →
        H (scaled a p) = sample a F (x + p • D) z := by
  obtain ⟨H, hH, hb, he⟩ := hd
  refine ⟨H, hH, hb, ?_, ?_⟩
  · simpa [sample] using he 0 (by simp [hR])
  rintro p ⟨hl, hu⟩
  rw [sample, add_right_comm]
  exact he p (by rw [abs_of_pos ((half_pos ht).trans_le hl)]; exact hu.trans_lt ht')

variable {a₀ : ℕ → Spacing} {F₀ : ℕ → (Fin n → Site) → ℝ} {y : Config 2 n}
    {w : Wick.Normal} {S : Finset (Fin n)} {p b : ℝ}

/-- Any estimate holding near all centers strictly forward along a cut
propagates to the original configuration, with a change in rate. -/
theorem CutFamily.propagate (hc : CutFamily a₀ F₀) (hy : Injective y)
    (hg : Wick.gap w S y) (hb : 0 < b)
    (hnext : ∀ u ∈ Set.Ioc 0 b, ∀ q : ℝ, 0 < q →
      ∃ U ∈ 𝓝 (Wick.move w S u y), Accuracy a₀ F₀ U q)
    (hp : 0 < p) : ∃ U ∈ 𝓝 y, Accuracy a₀ F₀ U p := by
  obtain ⟨δ, R, M, hδ, hR, hM, he⟩ :=
    hc.near (w := fun _ : Unit => w) (S := fun _ => S) hy (fun _ => hg)
  have hcost : 0 < dimensionCost (Coord n) * cost :=
    mul_pos (dimensionCost_pos _) (zero_lt_one.trans_le one_le_cost)
  obtain ⟨q, hq, hq', hcost'⟩ := choose_ratio hcost hp
  let t := min b (q * R) / 2
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : 2 * t ≤ b := by unfold t; rw [mul_div_cancel₀ _ (two_ne_zero)]; exact min_le_left _ _
  have ht₂ : 2 * t ≤ q * R := by
    unfold t
    rw [mul_div_cancel₀ _ (two_ne_zero)]
    exact min_le_right _ _
  have ht₃ : 2 * t < 2 * R := ht₂.trans_lt (mul_lt_mul_of_pos_right
    (hq'.trans_lt (by norm_num)) hR)

  let K := (fun u => Wick.move w S u y) '' Set.Icc (t / 2) (2 * t)
  have hK : IsCompact K := isCompact_Icc.image (Wick.continuous_move_time w S y)
  have hlocal (z : Config 2 n) (hz : z ∈ K) : ∃ U ∈ 𝓝 z, Accuracy a₀ F₀ U q := by
    obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := hz
    exact hnext u ⟨(half_pos ht).trans_le hu, hu'.trans ht₁⟩ q hq
  obtain ⟨γ, hγ, s, C, hs, hC, he'⟩ := Accuracy.compact hK hq.le hlocal
  let η := min (δ / 2) γ
  have hη : 0 < η := lt_min (half_pos hδ) hγ
  let r₀ := min (min t s) (δ / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min ht hs) (half_pos hδ)
  refine ⟨closedBall y η, closedBall_mem_nhds _ hη, r₀, 8 * M + C, hr₀, by positivity, ?_⟩
  filter_upwards [he, he'] with k hk hk'
  intro x hx r hr hr'
  let D := direction w S
  have hrt : r ≤ t := hr'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs : r ≤ s := hr'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hnear (z : Coord n → ℂ) (hz : ∀ i, z i ∈ Grid (a₀ k) r) :
      position (a₀ k) ∘ (x + displacement (a₀ k) z) ∈ closedBall y δ := by
    rw [mem_closedBall]
    have h₁ := (displacement_dist x hr.le hz).trans (hr'.trans (min_le_right _ _))
    have h₂ := (mem_closedBall.mp hx).trans (min_le_left _ _)
    exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves δ))
  have hmove (j : ℤ) (hj : (j : ℝ) * (a₀ k).val ∈ Set.Icc (t / 2) (2 * t)) :
      position (a₀ k) ∘ (x + j • D) ∈ cthickening γ K := by
    rw [show D = direction w S from rfl, position_move]
    apply mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem _ hj)
    rw [move_dist]
    exact (mem_closedBall.mp hx).trans (min_le_right _ _)

  refine Geometric.mono (q := dimensionCost (Coord n) * cost * q)
    (A := 8 * M + C) ?_ (by positivity) (mul_pos hcost hq).le le_rfl hcost'
  intro m hm h z hz
  refine extrapolate_error (J := fun j => sample (a₀ k) (F₀ k) (x + j • D))
    hR hM hC hq.le hq' ht₂ hm h hrt ?_ hz ?_
  · exact fun u hu => sample_disk ((hk _ (hnear u hu)).2 ()) hR ht ht₃
  exact fun j hj => hk' _ (hmove j hj) r hr hrs m hm h z hz

/-- Local ordinary-coordinate interpolation for every distinct
configuration, by strong induction on the finite set of equalities. -/
theorem CutFamily.local_accuracy (hc : CutFamily a₀ F₀) (hy : Injective y) (hp : 0 < p) :
    ∃ U ∈ 𝓝 y, Accuracy a₀ F₀ U p := by
  induction he : ties y using Finset.strongInductionOn generalizing y p with
  | _ s ih =>
    subst s
    by_cases hu : Wick.Untied y
    · exact hc.untied hy hu hp
    obtain ⟨v, T, hg, t, ht, hsub⟩ := untie_interval hy hu
    refine hc.propagate hy hg ht ?_ hp
    intro u hu q hq
    have hs := hsub u hu
    exact ih _ hs (ties_subset_injective hy hs.1) hq rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
