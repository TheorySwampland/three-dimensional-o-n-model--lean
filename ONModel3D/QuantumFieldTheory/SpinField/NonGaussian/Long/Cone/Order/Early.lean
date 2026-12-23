module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Dim

/-! Marks near the terminal site which are followed by another mark. Their total for local starts is at most a constant times the mass of the small window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₀ φ ψ F Ψ : Space → ℝ}
  {α s ρ₀ ρ δ e m J C₀ : ℝ} {l A B : List (Space → ℝ)} {T : Finset Space} {χ : Space → Space → ℝ}
  {σ : ∀ i, (M i).I → ℝ≥0∞}

theorem trade_ratio (G κ f φ : Space → ℝ) : trade G κ f φ = ratio G κ fun x => φ x * pot G f x :=
  funext fun _ => (mul_div_assoc ..).symm

/-- One mark before the terminal window F costs the double potential of F, uniformly in all other
data. -/
theorem Local.deep (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hφ : Window φ ρ₀) (hρ : ρ₀ < ρ) : ∃ D : ℝ, 0 < D ∧ ∀ κ₀ l F J, Window κ₀ ρ → Windows l ρ →
      Window F ρ → 0 ≤ J → (∀ x, ‖x‖ ≤ ρ → pot G (fun y => φ y * pot G F y) x ≤ J) →
      Below 𝒰 (fun i => (M i).read ((M i).spot κ₀) (l ++ [φ]) F)
        fun i => ENNReal.ofReal (D*J) * (M i).read ((M i).spot κ₀) l κ := by
  have hφρ := Window.mono hφ hρ.le
  obtain ⟨c,hc₀,hcl⟩ := hG.pot_lower hκ.window hκ.mass ρ
  refine ⟨(α+1)/c,by positivity,fun κ₀ l F J hκ₀ hl hF hJ hFJ => ?_⟩
  have hw : Window (fun x => φ x * pot G F x) ρ₀ :=
    Window.mul hφ (hG.pot_continuous hF.continuous (Window.compact hF)) (hG.pot_nonneg hF.nonneg)
  have h₁ := ((H.start κ₀ hκ₀).swap H.flat hG hα hκ hl hφρ hF fun i => .refl (M i) l).1
  have h₂ := H.upper hG hα hκ hκ₀ hl hw hρ
  have h₃ := H.smooth hG hα hκ hκ₀ hl (Window.mono hw hρ.le) (m := J/c) (by positivity)
    fun x hx => by
      calc _ ≤ J := hFJ x hx
        _ = J/c*c := by field_simp
        _ ≤ _ := by gcongr; exact hcl x hx
  simp only [trade_ratio] at h₁
  simp only [Medium.read,List.map_append,List.map_cons,List.map_nil] at h₂ ⊢
  refine (h₁.trans h₂).trans ((h₃.const_mul ENNReal.ofReal_ne_top).trans (.of_le (.of_forall
    fun i => ?_)))
  rw [← mul_assoc,← ENNReal.ofReal_mul hα]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right hc₀]
  linarith only [hJ]

/-- Windows whose sum is the cutoff between the radii s and ρ. -/
structure Cells (T : Finset Space) (χ : Space → Space → ℝ) (s ρ : ℝ) : Prop where
  window : ∀ p ∈ T, Window (χ p) ρ
  sum : ∀ x, ∑ p ∈ T, χ p x = cut s ρ x

theorem Medium.read_spots (M : Medium) (h : Cells T χ s ρ) (l : List (Space → ℝ)) (f : Space → ℝ) :
    ∑ p ∈ T, M.read (M.spot (χ p)) l f ≤ M.read (M.spot (cut s ρ)) l f := by
  have hm : 0 < M.volume^2 * M.unit := mul_pos (pow_pos M.volume_pos 2) M.unit_pos
  simp only [Medium.read,load,mass_start _ (M.spot _)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  simp only [Medium.spot]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p hp => div_nonneg ((h.window p hp).nonneg _) hm.le,
    ← Finset.sum_div,h.sum]

theorem Medium.read_cells (M : Medium) {σ : M.I → ℝ≥0∞} (h : Cells T χ s ρ)
    (A B : List (Space → ℝ)) (f : Space → ℝ) :
    ∑ p ∈ T, M.read σ (A ++ χ p :: B) f ≤ M.read σ (A ++ cut s ρ :: B) f := by
  have ht := M.tell_marks (σ := σ) (A := A.map M.mark) (B := B.map M.mark) (f := f) (T := T)
    (S := {0}) (w := χ) (u := fun _ => cut s ρ) (v := cut s ρ) (c := 0)
    (fun p hp => (h.window p hp).nonneg) (fun _ _ => cut_nonneg s ρ) (cut_nonneg s ρ) le_rfl
    fun x => by simp only [h.sum,Finset.sum_singleton,zero_mul,add_zero,le_refl]
  simp only [Finset.sum_singleton,ENNReal.ofReal_zero,zero_mul,add_zero] at ht
  simp only [Medium.read,List.map_append,List.map_cons]
  exact ht

/-- Marks in small windows before another mark, for local starts. -/
theorem Local.early (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hκ₀ : Window κ₀ ρ) (hA : Windows A ρ) (hB : Windows B ρ) (hφ : Window φ ρ₀)
    (hh : Window h ρ₀) (hρ : ρ₀ < ρ) (hs : s < ρ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ T χ δ Ψ e, Cells T χ s ρ →
      Window Ψ δ → 0 ≤ e → Dim G φ h ρ Ψ e → Below 𝒰 (fun i => ∑ p ∈ T, (M i).read ((M i).spot κ₀)
        (A ++ χ p :: (B ++ [φ])) fun b => h b * Ψ (p-b)) fun _ => C * ENNReal.ofReal e := by
  obtain ⟨D,hD,hd⟩ := H.deep hG hα hκ hφ hρ
  have hhρ := Window.mono hh hρ.le
  obtain ⟨C,hC,hc⟩ := (H.start κ₀ hκ₀).bounded (A ++ cut s ρ :: B) κ
    (hA.append (Windows.append (l := [cut s ρ]) (.single (cut_window hs)) hB)) hκ.window
  refine ⟨ENNReal.ofReal D * C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,
    fun T χ δ Ψ e hT hΨ he hD' => ?_⟩
  have hp (p) (hp : p ∈ T) := hd κ₀ (A ++ χ p :: B) (fun b => h b * Ψ (p-b)) e hκ₀
    (hA.append (Windows.append (l := [χ p]) (.single (hT.window p hp)) hB))
    (Window.mul hhρ (hΨ.continuous.comp (continuous_const.sub continuous_id)) fun _ => hΨ.nonneg _)
    he (hD' p)
  simp only [List.append_assoc,List.cons_append] at hp
  refine (Below.sum T hp).trans (.of_le (hc.mono fun i hi => ?_))
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (((M i).read_cells hT A B κ).trans hi) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hD.le,mul_right_comm]

/-- The same when the small windows are the start weights. -/
theorem Local.early_start (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hB : Windows B ρ) (hφ : Window φ ρ₀) (hh : Window h ρ₀) (hρ : ρ₀ < ρ) (hs : s < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ T χ δ Ψ e, Cells T χ s ρ → Window Ψ δ → 0 ≤ e →
      Dim G φ h ρ Ψ e → Below 𝒰 (fun i => ∑ p ∈ T, (M i).read ((M i).spot (χ p)) (B ++ [φ]) fun b => h b * Ψ (p-b))
        fun _ => C * ENNReal.ofReal e := by
  obtain ⟨D,hD,hd⟩ := H.deep hG hα hκ hφ hρ
  have hhρ := Window.mono hh hρ.le
  obtain ⟨C,hC,hc⟩ := (H.start _ (cut_window hs)).bounded B κ hB hκ.window
  refine ⟨ENNReal.ofReal D * C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,
    fun T χ δ Ψ e hT hΨ he hD' => ?_⟩
  have hp (p) (hp : p ∈ T) := hd (χ p) B (fun b => h b * Ψ (p-b)) e (hT.window p hp) hB
    (Window.mul hhρ (hΨ.continuous.comp (continuous_const.sub continuous_id)) fun _ => hΨ.nonneg _)
    he (hD' p)
  refine (Below.sum T hp).trans (.of_le (hc.mono fun i hi => ?_))
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (((M i).read_spots hT B κ).trans hi) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hD.le,mul_right_comm]

/-- A bound for all fine partitions is a bound for the moving window. -/
theorem Start.pin_cells (hσ : Start 𝒰 M ρ σ) (hA : Windows A ρ) (hB : Windows B ρ)
    (hh : Window h ρ₀) (hs : ρ₀ + δ ≤ s) (hs' : s < ρ) (hΨ : Focus G C₀ Ψ δ) {R : ι → ℝ≥0∞}
    (hR : ∀ T χ, Cells T χ s ρ → Below 𝒰 (fun i => ∑ p ∈ T, (M i).read (σ i) (A ++ χ p :: B)
      fun b => h b * Ψ (p-b)) R) :
    Below 𝒰 (fun i => (M i).pin (σ i) (A.map (M i).mark) Ψ (B.map (M i).mark) h) R := by
  have hhρ := Window.mono hh (by linarith only [hΨ.scale_nonneg,hs,hs'] : ρ₀ ≤ ρ)
  obtain ⟨C,hC,hc⟩ := hσ.bounded (A ++ cut s ρ :: B) h
    (hA.append (Windows.append (l := [cut s ρ]) (.single (cut_window hs')) hB)) hhρ
  refine .absorb hC hc fun ε hε ht => ?_
  obtain ⟨d,hd,ho⟩ := Window.uniform hΨ.window (ENNReal.toReal_pos hε ht)
  obtain ⟨T,χ,h₁,h₂,h₃⟩ := exists_cells hs' hd
  refine Below.trans (.of_le (.of_forall fun i => ?_)) ((hR T χ ⟨h₁,h₂⟩).add (Below.refl _))
  have hp := ((M i).moving_cells hh hΨ.window hs hs' h₁ h₂ h₃ ENNReal.toReal_nonneg ho
    ((M i).link (σ i) (A.map (M i).mark) (B.map (M i).mark))).1
  simp only [← Medium.pin_link,← Medium.tell_link,ENNReal.ofReal_toReal ht] at hp
  simp only [Medium.read,List.map_append,List.map_cons]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
