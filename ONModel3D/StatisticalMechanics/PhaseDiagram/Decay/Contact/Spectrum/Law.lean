module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Row

/-! The planar quantities of a window on a finite ferromagnetic graph: positivity of
the responses, the loss of a response in the presence of one bridge and the bound
of the fourth charge contact by the fourth power of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels continuous_labels table table_nonneg)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {f q a : I → ℝ} {S : Finset I}

/-- Four derivatives of a log-concave family with nonnegative terms. -/
theorem fourth_le {F : ℕ → ℝ → ℝ} (hd : ∀ k s, HasDerivAt (F k) (F (k + 1) s) s)
    (h0 : ∀ k s, 0 ≤ s → 0 ≤ F k s)
    (hl : ∀ k s, 0 ≤ s → F (k + 2) s * F k s ≤ F (k + 1) s * F (k + 1) s) (h1 : F 0 0 = 1) :
    F 4 0 ≤ F 1 0 ^ 4 := by
  rcases (h0 4 0 le_rfl).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  have hc (k : ℕ) : ContinuousOn (F k) (Set.Ici 0) := fun s _ => (hd k s).continuousAt.continuousWithinAt
  have hp4 : ∀ s, 0 < s → 0 < F 4 s := fun s hs => hz.trans_le
    (monotoneOn_of_deriv_nonneg (convex_Ici 0) (hc 4)
      (fun s _ => (hd 4 s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; rw [(hd 4 s).deriv]; exact h0 5 s (le_of_lt hs))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs.le)
  have hstep (k : ℕ) (h : ∀ s, 0 < s → 0 < F (k + 1) s) (s : ℝ) (hs : 0 < s) : 0 < F k s :=
    (h0 k 0 le_rfl).trans_lt (strictMonoOn_of_deriv_pos (convex_Ici 0) (hc k)
      (fun s hs => by rw [interior_Ici] at hs; rw [(hd k s).deriv]; exact h s hs)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs)
  have hp3 := hstep 3 hp4
  have hp2 := hstep 2 hp3
  have hp1 := hstep 1 hp2
  have hp0 := hstep 0 hp1
  have hm (s : ℝ) (hs : 0 < s) : F 4 s * F 0 s ^ 3 ≤ F 1 s ^ 4 := by
    have a0 := hp0 s hs
    have a1 := hp1 s hs
    have a2 := hp2 s hs
    have a3 := hp3 s hs
    have b1 : F 2 s ≤ F 1 s / F 0 s * F 1 s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ a0]; exact hl 0 s hs.le
    have b2 : F 3 s ≤ F 1 s / F 0 s * F 2 s := by
      have := hl 1 s hs.le
      refine le_of_mul_le_mul_right (this.trans ?_) a1
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right b1 a2.le
    have b3 : F 4 s ≤ F 1 s / F 0 s * F 3 s := by
      have := hl 2 s hs.le
      refine le_of_mul_le_mul_right (this.trans ?_) a2
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right b2 a3.le
    have hu : 0 ≤ F 1 s / F 0 s := (div_pos a1 a0).le
    have b4 : F 4 s ≤ (F 1 s / F 0 s) ^ 4 * F 0 s := by
      calc F 4 s ≤ F 1 s / F 0 s * F 3 s := b3
        _ ≤ F 1 s / F 0 s * (F 1 s / F 0 s * F 2 s) := mul_le_mul_of_nonneg_left b2 hu
        _ ≤ F 1 s / F 0 s * (F 1 s / F 0 s * (F 1 s / F 0 s * F 1 s)) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ (F 1 s / F 0 s) ^ 4 * F 0 s * F 0 s ^ 3 := by gcongr
      _ = _ := by field_simp
  have ht (k : ℕ) : Tendsto (F k) (𝓝[>] 0) (𝓝 (F k 0)) :=
    (hd k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto ((ht 4).mul ((ht 0).pow 3)) ((ht 1).pow 4)
    (eventually_nhdsWithin_of_forall fun s hs => hm s hs)
  simpa [h1] using this

/-- The window read on the finite set of sites. -/
def cut (S : Finset I) (f : I → ℝ) (x : I) : ℝ := by
  classical exact if x ∈ S then f x else 0

/-- The unit window. -/
def dot (x : I) : I → ℝ := by classical exact Pi.single x 1

omit [Fintype I] in
theorem cut_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ cut S f := fun x => by
  rw [cut]; split_ifs; exacts [hf x, le_rfl]

omit [Fintype I] in
theorem dot_nonneg (x : I) : 0 ≤ dot x := by classical exact Pi.single_nonneg.mpr zero_le_one

theorem wave_eq (i j : Fin N) (S : Finset I) (f : I → ℝ) : wave i j S f = value i j (cut S f) := by
  classical
  funext σ
  simp only [wave, value, cut, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem coord_eq (i j : Fin N) (x : I) (σ : I → Spin N) : coord i j (σ x) = value i j (dot x) σ := by
  classical
  rw [value, Finset.sum_eq_single x]
  · simp [dot]
  · intro y _ hy; simp [dot, hy]
  · simp

theorem load_zero' (hij : i ≠ j) (q : I → ℝ) (P : List (I → ℝ)) : load u v J i j 0 q P [] =
    (cmean (exchange u v J) fun σ => labels i j P (Multiset.replicate P.length q) σ).re /
      P.length.factorial := by
  rw [load_zero hij, table, ← cmean_re (continuous_exchange (u := u) (v := v) (J := J) N)
    (continuous_labels i j _ _)]

theorem reach_eq (hij : i ≠ j) (S : Finset I) (f : I → ℝ) (x : I) :
    reach (gibbs (exchange u v J)) i j S f x = load u v J i j 0 (cut S f) [dot x] [] := by
  rw [load_zero' hij, reach, corr_gibbs]
  simp [labels, wave_eq, coord_eq]

theorem level_eq (hij : i ≠ j) (S : Finset I) (f : I → ℝ) :
    level (gibbs (exchange u v J)) i j S f = load u v J i j 0 (cut S f) [cut S f] [] := by
  rw [load_zero' hij, level, corr_gibbs]
  simp [labels, wave_eq]

variable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)

include hij

theorem load_one (q : I → ℝ) : load u v J i j 0 q [] [] = 1 := by
  rw [load_zero hij]
  simp [table, labels, LayerBridge.Capacity.mean_const
    (continuous_exchange (u := u) (v := v) (J := J) N)]

include hJ

theorem kernel_nonneg (x y : I) : 0 ≤ kernel (gibbs (exchange u v J)) i j x y := by
  have h := table_nonneg (u := u) (v := v) (P := {dot x}) (M := {dot y}) hij hJ
    (by simpa using dot_nonneg x) (by simpa using dot_nonneg y)
  rw [table, ← cmean_re (continuous_exchange (u := u) (v := v) (J := J) N)
    (continuous_labels i j _ _)] at h
  rw [kernel, corr_gibbs]
  refine h.trans_eq (congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_))
  simp [labels, coord_eq]

theorem reach_nonneg (hf : ∀ x, 0 ≤ f x) (x : I) :
    0 ≤ reach (gibbs (exchange u v J)) i j S f x := by
  rw [reach_eq hij]
  exact load_nonneg hij hJ le_rfl (cut_nonneg hf) (by simpa using dot_nonneg x) (by simp)

theorem loss_nonneg [Nonempty I] (hf : ∀ x, 0 ≤ f x) (x : I) :
    0 ≤ loss (gibbs (exchange u v J)) i j S f x := by
  have h := load_rayleigh (u := u) (v := v) (P := []) (M := []) hij hJ 0 (cut S f)
    (dot_nonneg x) (cut_nonneg (S := S) hf) (by simp) (by simp)
  rw [load_one hij, mul_one, ← level_eq hij, ← reach_eq hij] at h
  have he : load u v J i j 0 (cut S f) [dot x, cut S f] [] =
      corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) * wave i j S f σ *
        conj (wave i j S f σ) ^ 2) / 2 := by
    rw [load_zero' hij, corr_gibbs]
    refine congrArg₂ (fun F r => (cmean (exchange u v J) F).re / r) (funext fun σ => ?_) (by simp)
    simp [labels, wave_eq, coord_eq, sq]
  rw [he] at h
  exact sub_nonneg.mpr h

theorem touch_le [Nonempty I] (hf : ∀ x, 0 ≤ f x) (B : Finset I) :
    touch (gibbs (exchange u v J)) i j S f B ≤
      ∑ x ∈ B, reach (gibbs (exchange u v J)) i j S f x ^ 4 := by
  refine Finset.sum_le_sum fun x _ => ?_
  have hg := cut_nonneg (S := S) hf
  have ha := dot_nonneg x
  have h := fourth_le (F := fun k s => load u v J i j (0 + s • dot x) (cut S f)
    (List.replicate k (dot x)) []) (fun k s => hasDerivAt_load u v J i j 0 (cut S f) (dot x) _ [] s)
    (fun k s hs => load_nonneg hij hJ (add_smul_nonneg le_rfl ha hs) hg
      (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact ha) (by simp))
    (fun k s hs => load_rayleigh hij hJ _ _ ha ha
      (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact ha) (by simp))
    (by simpa using load_one hij (cut S f))
  simp only [zero_smul, add_zero] at h
  rw [reach_eq hij]
  refine le_trans (le_of_eq ?_) h
  rw [load_zero' hij, corr_gibbs]
  refine congrArg₂ (fun F r => (cmean (exchange u v J) F).re / r) (funext fun σ => ?_)
    (by norm_num [Nat.factorial])
  simp [labels, wave_eq, coord_eq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
