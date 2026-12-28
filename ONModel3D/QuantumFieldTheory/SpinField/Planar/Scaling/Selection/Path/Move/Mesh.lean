module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report

/-! One pair of actual speed windows suffices to transport the finite insertion reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Meet Meet.Weight Series
open scoped Topology

variable {Ω X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w v K L : ℕ → ℝ}
    {p q : Family ℕ X E} {T : Space Ω E ℝ} {Z Z' : ℕ → E} {x : ℕ → X} {m : ℕ}
    {G G' : ℕ → ℕ → FormalMultilinearSeries ℝ X E}

theorem window_bound (hw : PositiveScale l w) (hv : PositiveScale l v)
    (h : v =O[l] w) : window w =O[l] window v := by
  obtain ⟨C,hC,hc⟩ := h.exists_pos
  apply IsBigO.of_bound 2
  filter_upwards [hw.pos,hv.pos,hw.large,hv.large,hc.bound,
    hv.window_top.eventually_ge_atTop (Real.log C)] with n hn hn' hw' hv' he hlog
  rw [Real.norm_of_nonneg hn.le] at he
  rw [Real.norm_of_nonneg hn'.le] at he
  rw [Real.norm_of_nonneg (zero_le_one.trans hw'),Real.norm_of_nonneg (zero_le_one.trans hv')]
  have hh := Real.log_le_log hn' he
  rw [Real.log_mul hC.ne' hn.ne'] at hh
  unfold window at hlog ⊢
  linarith only [hlog,hh]

omit [NormedSpace ℝ X] in
theorem next_room (hs : Small l x w) (hw : ∀ᶠ n in l, 0 < w n)
    (hv : PositiveScale l v) (h : v =O[l] w) (hm : 0 < m)
    (hL : ∀ᶠ n in l, 0 ≤ L n) (hl : window v =o[l] L) :
    Room l (scale x w m) (threshold v L) (actual v L) := by
  obtain ⟨h₁,h₂,_⟩ := separation hv hL hl
  have hu := (window_le hs hw hm).trans (window_bound ⟨hw,hs.speed⟩ hv h)
  exact Room.of_little (hs.positive hw hm) (hu.trans_isLittleO h₁) h₂
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

/-- The common test scale is selected from the source. The target may have a
different cutoff and a smaller speed. -/
theorem transport (hw : PositiveScale l w) (hv : PositiveScale l v)
    (h : v =O[l] w) (hm : 0 < m) (hx : x =O[l] w)
    (hK : ∀ᶠ n in l, 0 ≤ K n) (hk : window w =o[l] K)
    (hL : ∀ᶠ n in l, 0 ≤ L n) (hl : window v =o[l] L)
    (hp : Data l T (threshold w K) (actual w K) p Z G)
    (hq : Data l T (threshold v L) (actual v L) q Z' G')
    (he : let a := scale x w m
      ∀ k : ℕ, ∀ᶠ B in atTop, ∀ᶠ D in atTop,
        Report l a x T (T.layer a G B D) (T.layer a G' B D) k) :
    BoundedCoeff l p ∧ BoundedCoeff l q ∧ Translates l w x p q := by
  have hs : Small l x w := ⟨hx.trans_tendsto hw.zero,hw.zero,hw.pos.mono fun _ h => h.le⟩
  have ha := hs.positive hw.pos hm
  have hn : ∀ᶠ n in l, ‖x n‖ ≤ scale x w m n :=
    hs.nonneg.mono fun _ hi => le_add_of_nonneg_right (pow_nonneg hi _)
  have h₁ := room hs hw.pos hm hK hk
  have h₂ := next_room hs hw.pos hv h hm hL hl
  exact ⟨(hp.estimate ha h₁).bounded,(hq.estimate ha h₂).bounded,
    (of_reports T hp hq ha hn h₁ h₂ he).of_scale (scale_bound hw.zero hx hm)⟩

open Speed

theorem mesh_cost {H : ℝ → ℝ} {s₀ ℓ β : ℝ} (hH : Envelope H ℓ)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (ht : l ≤ atTop)
    (he : w = cost H β s₀ ℓ) :
    PositiveScale l w ∧ PositiveScale l (fun n => w (n+1)) ∧
      (fun n => w (n+1)) =O[l] w := by
  subst w
  have hw : ∀ n, 0 < cost H β s₀ ℓ n :=
    fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  have hz := hH.tendsto_cost s₀ hℓ hβ
  exact ⟨⟨Eventually.of_forall hw,hz.mono_left ht⟩,
    ⟨Eventually.of_forall fun n => hw (n+1),(hz.comp (tendsto_add_atTop_nat 1)).mono_left ht⟩,
    (hH.next_cost s₀ hℓ hβ).mono ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
