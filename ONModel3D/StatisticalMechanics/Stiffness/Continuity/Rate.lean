module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Lipschitz

/-! A density with tame mixed readings changes at most linearly along the
normal of a frame with one half period. The rate is the weighted mass along
the common tangential angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {F : Frame} {G : Torus → ℝ} {u u' : Torus}

theorem modeIntegral_congr (ha : wave F.a u' = wave F.a u) (hb : wave F.b u' = wave F.b u)
    (N : ℕ) (x : Site) (w : ℂ) : modeIntegral F N u' G x w = modeIntegral F N u G x w := by
  simp only [modeIntegral,F.bump_congr ha hb]

theorem center_gap (N : ℕ) (x : Site) (u : Torus) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |(wave x u).im| ≤ ‖1 - (radius N * conj (wave x u)) * (s:ℂ)‖ := by
  have h := abs_im_le_norm_one_sub (mul_nonneg (radius_nonneg N) hs.1)
    (show ‖conj (wave x u)‖ = 1 by rw [RCLike.norm_conj,norm_wave])
  rw [Complex.conj_im,abs_neg,Complex.ofReal_mul] at h
  rwa [mul_right_comm]

theorem radius_mul_le (N : ℕ) (z : ℂ) : ‖(radius N : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg z) (norm_radius N).le

theorem marked_sub_le {e : Site} {N : ℕ} {M σ δ : ℝ} (hG : Integrable G haar)
    (hT : ∀ x, x = F.normal.v ∨ x = e ∨ x = F.normal.v - e → Tame M (fun j => ∫ t,
      wave F.normal.v t ^ j * (wave x t * ((F.bump N (t - u) * G t : ℝ) : ℂ)) ∂haar))
    (ha : wave F.a u' = wave F.a u) (hb : wave F.b u' = wave F.b u) (hσ : 0 < σ)
    (hu : σ ≤ |(wave F.normal.v u).im|) (hu' : σ ≤ |(wave F.normal.v u').im|)
    (hδ : ‖wave F.normal.v u - wave F.normal.v u'‖ + ‖wave e u - wave e u'‖ ≤ δ) :
    |marked F e N u G - marked F e N u' G| ≤ 8 * δ / σ ^ 2 * M := by
  let w (y : Torus) : ℂ := radius N * conj (wave F.normal.v y)
  let I (x : Site) (y : Torus) : ℂ := modeIntegral F N u G x (w y)
  have h1 : σ ≤ 1 := hu.trans ((Complex.abs_im_le_norm _).trans_eq (norm_wave _ _))
  have hv : ‖w u - w u'‖ ≤ ‖wave F.normal.v u - wave F.normal.v u'‖ := by
    change ‖(radius N : ℂ) * _ - (radius N : ℂ) * _‖ ≤ _
    rw [← mul_sub,← map_sub]
    exact (radius_mul_le N _).trans_eq (RCLike.norm_conj _)
  have hvδ : ‖w u - w u'‖ ≤ δ := hv.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hδ)
  have hwn (y : Torus) : ‖w y‖ ≤ 1 := (norm_center N F.normal.v y).le
  have hb' (x : Site) (hx : x = F.normal.v ∨ x = e ∨ x = F.normal.v - e) {A A' : ℂ}
      (hA' : ‖A'‖ ≤ 1) (hA : ‖A - A'‖ ≤ δ) :
      ‖A * I x u - A' * I x u'‖ ≤ 2 * δ / σ ^ 2 * M :=
    (hT x hx).resolvent_sub (integrable_wave_mul (integrable_bump hG N u).ofReal x)
      (norm_center N F.normal.v u) (norm_center N F.normal.v u') hσ h1
      (fun s hs => hu.trans (center_gap N _ u s hs))
      (fun s hs => hu'.trans (center_gap N _ u' s hs)) hA' hA hvδ
  have h₁ := hb' F.normal.v (.inl rfl) (hwn u') hvδ
  have h₂ := hb' e (.inr (.inl rfl)) (A := conj (wave e u)) (A' := conj (wave e u'))
    (by rw [RCLike.norm_conj,norm_wave]) (by
      rw [← map_sub,RCLike.norm_conj]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hδ)
  have h₃ := hb' (F.normal.v - e) (.inr (.inr rfl)) (A := wave e u * w u)
    (A' := wave e u' * w u') (by rw [norm_mul,norm_wave,one_mul]; exact hwn u') (by
      have he : wave e u * w u - wave e u' * w u' =
          wave e u * (w u - w u') + (wave e u - wave e u') * w u' := by ring
      rw [he]
      refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hδ)
      · rw [norm_mul,norm_wave,one_mul]
        exact hv
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hwn u'))
  rw [marked_eq hG,marked_eq hG]
  simp only [F.bump_congr ha hb,modeIntegral_congr ha hb,add_sub_add_left_eq_sub]
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have he : 2 * (w u * I F.normal.v u) + conj (wave e u) * I e u +
      wave e u * w u * I (F.normal.v - e) u - (2 * (w u' * I F.normal.v u') +
        conj (wave e u') * I e u' + wave e u' * w u' * I (F.normal.v - e) u') =
      2 * (w u * I F.normal.v u - w u' * I F.normal.v u') +
        (conj (wave e u) * I e u - conj (wave e u') * I e u') +
        (wave e u * w u * I (F.normal.v - e) u - wave e u' * w u' * I (F.normal.v - e) u') := by
    ring
  refine (congrArg norm he).trans_le (((norm_add_le _ _).trans (add_le_add_left
    (norm_add_le _ _) _)).trans ?_)
  rw [norm_mul,Complex.norm_ofNat]
  calc
    _ ≤ 2 * (2 * δ / σ ^ 2 * M) + 2 * δ / σ ^ 2 * M + 2 * δ / σ ^ 2 * M := by linarith
    _ = _ := by ring

/-- The marked peaks read one value. -/
theorem tendsto_marked (h : F.HalfPeriod) (hG : Integrable G haar) (hu : ContinuousAt G u)
    (hs : ContinuousAt G (u + h.shift)) :
    Tendsto (fun N => marked F h.mark N u G) atTop (𝓝 (G u)) := by
  have hc : Continuous fun t => 1 + (wave h.mark (t - u)).re :=
    continuous_const.add (Complex.continuous_re.comp
      ((continuous_wave h.mark).comp (continuous_id.sub continuous_const)))
  obtain ⟨M,hM⟩ := (isCompact_range hc).isBounded.exists_norm_le
  have hi : Integrable (fun t => (1 + (wave h.mark (t - u)).re) * G t) haar :=
    hG.bdd_mul hc.aestronglyMeasurable (.of_forall fun t => hM _ (Set.mem_range_self t))
  have ht := h.tendsto_double hi (hc.continuousAt.mul hu) (hc.continuousAt.mul hs)
  have h1 : wave h.mark (u + h.shift - u) = -1 := by rw [add_sub_cancel_left,h.mark_shift]
  simp only [sub_self,wave_zero_right,h1,Complex.one_re,Complex.neg_re] at ht
  rw [show ((1 + 1) * G u + (1 + -1) * G (u + h.shift)) / 2 = G u by ring] at ht
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
