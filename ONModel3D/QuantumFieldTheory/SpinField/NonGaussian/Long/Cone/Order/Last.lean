module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Focus

/-! A last mark near the actual terminal site. By the exchange it reproduces the terminal window, with the potential of the common window in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

/-- The mark which stands for the terminal window h before the common window κ. -/
def ratio (G κ h : Space → ℝ) (x : Space) : ℝ := h x / pot G κ x

theorem Base.ratio_window {G κ h : Space → ℝ} {ρ : ℝ} (hκ : Base κ ρ) (hG : Regular G)
    (hh : Window h ρ) : Window (ratio G κ h) ρ := by
  have hi : Continuous fun x => (pot G κ x)⁻¹ :=
    (hG.pot_continuous hκ.window.continuous (Window.compact hκ.window)).inv₀
      fun x => (hκ.pot_pos hG x).ne'
  exact Window.mul hh hi fun x => (inv_pos.mpr (hκ.pot_pos hG x)).le

/-- Linear comparison of the marks at one place of the list. -/
theorem Medium.tell_marks (M : Medium) {σ : M.I → ℝ≥0∞} {A B : List (M.I → ℝ≥0∞)} {f v : Space → ℝ}
    {K : Type*} {T S : Finset K} {w u : K → Space → ℝ} {c : ℝ} (hw : ∀ p ∈ T, ∀ x, 0 ≤ w p x)
    (hu : ∀ p ∈ S, ∀ x, 0 ≤ u p x) (hv : ∀ x, 0 ≤ v x) (hc : 0 ≤ c)
    (h : ∀ x, ∑ p ∈ T, w p x ≤ ∑ p ∈ S, u p x + c * v x) :
    ∑ p ∈ T, M.tell σ (A ++ M.mark (w p) :: B) f ≤ ∑ p ∈ S, M.tell σ (A ++ M.mark (u p) :: B) f +
      ENNReal.ofReal c * M.tell σ (A ++ M.mark v :: B) f := by
  have hm : 0 < M.volume * M.time := mul_pos M.volume_pos M.time_pos
  have hs (R : Finset K) (z : K → Space → ℝ) (hz : ∀ p ∈ R, ∀ x, 0 ≤ z p x) :
      ∑ p ∈ R, M.tell σ (A ++ M.mark (z p) :: B) f = ∑ y, ENNReal.ofReal
        ((∑ p ∈ R, z p (M.place y)) / (M.volume * M.time)) *
        load M.graph σ (A ++ Pi.single y 1 :: B) (M.raw f) M.q := by
    simp only [Medium.tell,load_middle _ (M.mark _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg fun p hp =>
      div_nonneg (hz p hp _) hm.le]
    rfl
  rw [hs T w hw,hs S u hu,Medium.tell,load_middle _ (M.mark v),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul_left ?_ _
  rw [Medium.mark,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add
    (div_nonneg (Finset.sum_nonneg fun p hp => hu p hp _) hm.le)
    (mul_nonneg hc (div_nonneg (hv _) hm.le)),mul_div_assoc',← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h _) hm.le)

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ Ψ : Space → ℝ}
  {α s ρ₀ ρ δ e C₀ : ℝ} {l : List (Space → ℝ)} {σ : ∀ i, (M i).I → ℝ≥0∞}

/-- A last mark in a small window around the terminal site stands for the terminal window. -/
theorem Start.last (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hκ : Base κ ρ) (hl : Windows l ρ) (hh : Window h ρ₀) (hs : ρ₀ + δ ≤ s) (hρ : s < ρ)
    (hΨ : Focus G C₀ Ψ δ) (he : 0 < e) (ho : ∀ x y, ‖x-y‖ ≤ δ → |h x - h y| ≤ e)
    {L : ∀ i, List ((M i).I → ℝ≥0∞)} (hL : ∀ i, (M i).Under (L i) l) :
    Below 𝒰 (fun i => (M i).pin (σ i) (L i) Ψ [] h) (fun i => (M i).tell (σ i) (L i ++ [(M i).mark (ratio G κ h)]) κ +
      ENNReal.ofReal (2*e) * (M i).tell (σ i) (L i ++ [(M i).mark (ratio G κ (cut s ρ))]) κ) ∧
    Below 𝒰 (fun i => (M i).tell (σ i) (L i ++ [(M i).mark (ratio G κ h)]) κ) (fun i => (M i).pin (σ i) (L i) Ψ [] h +
      ENNReal.ofReal (2*e) * (M i).tell (σ i) (L i ++ [(M i).mark (ratio G κ (cut s ρ))]) κ) := by
  have hhρ : Window h ρ := Window.mono hh (by linarith only [hΨ.scale_nonneg,hs,hρ])
  have hc := cut_window hρ
  obtain ⟨B,hB,hb⟩ := hG.pot_bounded hh.continuous (Window.compact hh) ρ
  obtain ⟨C,hC,hcC⟩ := hσ.bounded (l ++ [cut s ρ]) h (hl.append (.single hc)) hhρ
  replace hcC : ∀ᶠ i in 𝒰, (M i).tell (σ i) (L i ++ [(M i).mark (cut s ρ)]) h ≤ C :=
    hcC.mono fun i hi => (((hL i).append (.refl _ [cut s ρ])).tell h).trans hi
  have hcell (ε : ℝ≥0∞) (hε : ε ≠ 0) (ht : ε ≠ ⊤) : ∃ (T : Finset Space) (χ : Space → Space → ℝ),
      (∀ p ∈ T, Window (χ p) ρ) ∧
      (∀ i, (M i).pin (σ i) (L i) Ψ [] h ≤
          ∑ p ∈ T, (M i).tell (σ i) (L i ++ [(M i).mark (χ p)]) (fun b => h b * Ψ (p-b)) +
            ε * (M i).tell (σ i) (L i ++ [(M i).mark (cut s ρ)]) h ∧
        ∑ p ∈ T, (M i).tell (σ i) (L i ++ [(M i).mark (χ p)]) (fun b => h b * Ψ (p-b)) ≤
          (M i).pin (σ i) (L i) Ψ [] h + ε * (M i).tell (σ i) (L i ++ [(M i).mark (cut s ρ)]) h) ∧
      ∀ x, |(∑ p ∈ T, trade G κ (fun b => h b * Ψ (p-b)) (χ p) x) - ratio G κ h x| ≤
        2*e * ratio G κ (cut s ρ) x := by
    set ω := min ε.toReal (e/B)
    have hω : 0 < ω := lt_min (ENNReal.toReal_pos hε ht) (div_pos he hB)
    obtain ⟨d,hd,ho'⟩ := Window.uniform hΨ.window hω
    obtain ⟨T,χ,h₁,h₂,h₃⟩ := exists_cells hρ hd
    refine ⟨T,χ,h₁,fun i => ?_,fun x => ?_⟩
    · have hp := (M i).moving_cells hh hΨ.window hs hρ h₁ h₂ h₃ hω.le ho' ((M i).link (σ i) (L i) [])
      simp only [← Medium.pin_link,← Medium.tell_link] at hp
      have hωε : ENNReal.ofReal ω ≤ ε :=
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (ENNReal.ofReal_toReal ht).le
      exact ⟨hp.1.trans (add_le_add_right (mul_le_mul_left hωε _) _),
        hp.2.trans (add_le_add_right (mul_le_mul_left hωε _) _)⟩
    · have hx := hΨ.cells hG hh hs hρ h₁ h₂ h₃ ho' hω.le ho hb x
      have hp := hκ.pot_pos hG x
      have hsum : (∑ p ∈ T, trade G κ (fun b => h b * Ψ (p-b)) (χ p) x) =
          (∑ p ∈ T, χ p x * pot G (fun b => h b * Ψ (p-b)) x) / pot G κ x := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ => (mul_div_assoc ..).symm
      rw [hsum,ratio,ratio,← sub_div,abs_div,abs_of_pos hp,mul_div_assoc']
      refine div_le_div_of_nonneg_right (hx.trans ?_) hp.le
      refine mul_le_mul_of_nonneg_right ?_ (cut_nonneg s ρ x)
      have : ω*B ≤ e := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le).trans_eq
        (div_mul_cancel₀ e hB.ne')
      linarith only [this]
  have hhp (p : Space) : Window (fun b => h b * Ψ (p-b)) ρ :=
    Window.mul hhρ (hΨ.window.continuous.comp (continuous_const.sub continuous_id))
      fun _ => hΨ.window.nonneg _
  have hrh := hκ.ratio_window hG hhρ
  have hrc := hκ.ratio_window hG hc
  have htr (p : Space) (χ : Space → ℝ) (hχ : Window χ ρ) :=
    hκ.trade_window hG hχ (hhp p).continuous (Window.compact (hhp p)) (hhp p).nonneg
  constructor
  · refine .absorb hC hcC fun ε hε ht => ?_
    obtain ⟨T,χ,hχ,hpin,hx⟩ := hcell ε hε ht
    refine Below.trans (.of_le (.of_forall fun i => (hpin i).1)) (Below.add ?_ (Below.refl _))
    refine Below.trans (Below.sum T fun p hp => (hσ.swap hM hG hα hκ hl (hχ p hp) (hhp p) hL).1)
      (.of_le (.of_forall fun i => ?_))
    have h := (M i).tell_marks (σ := σ i) (A := L i) (B := []) (f := κ) (T := T) (S := {0})
      (w := fun p => trade G κ (fun b => h b * Ψ (p-b)) (χ p)) (u := fun _ => ratio G κ h)
      (v := ratio G κ (cut s ρ)) (c := 2*e) (fun p hp => (htr p _ (hχ p hp)).nonneg)
      (fun _ _ => hrh.nonneg) hrc.nonneg (by positivity) fun x => by
        have := (abs_le.mp (hx x)).2
        simp only [Finset.sum_singleton]
        linarith only [this]
    simpa only [Finset.sum_singleton] using h
  · refine .absorb hC hcC fun ε hε ht => ?_
    obtain ⟨T,χ,hχ,hpin,hx⟩ := hcell ε hε ht
    have hstep : Below 𝒰 (fun i => ∑ p ∈ T, (M i).tell (σ i)
        (L i ++ [(M i).mark (trade G κ (fun b => h b * Ψ (p-b)) (χ p))]) κ) fun i =>
          (M i).pin (σ i) (L i) Ψ [] h + ε * (M i).tell (σ i) (L i ++ [(M i).mark (cut s ρ)]) h :=
      (Below.sum T fun p hp => (hσ.swap hM hG hα hκ hl (hχ p hp) (hhp p) hL).2).trans
        (.of_le (.of_forall fun i => (hpin i).2))
    refine Below.trans (.of_le (.of_forall fun i => ?_))
      ((hstep.add (Below.refl fun i => ENNReal.ofReal (2*e) *
        (M i).tell (σ i) (L i ++ [(M i).mark (ratio G κ (cut s ρ))]) κ)).trans
          (.of_le (.of_forall fun i => (add_right_comm ..).le)))
    have h := (M i).tell_marks (σ := σ i) (A := L i) (B := []) (f := κ) (S := T) (T := {0})
      (u := fun p => trade G κ (fun b => h b * Ψ (p-b)) (χ p)) (w := fun _ => ratio G κ h)
      (v := ratio G κ (cut s ρ)) (c := 2*e) (fun _ _ => hrh.nonneg)
      (fun p hp => (htr p _ (hχ p hp)).nonneg) hrc.nonneg (by positivity) fun x => by
        have := (abs_le.mp (hx x)).1
        simp only [Finset.sum_singleton]
        linarith only [this]
    simpa only [Finset.sum_singleton] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
