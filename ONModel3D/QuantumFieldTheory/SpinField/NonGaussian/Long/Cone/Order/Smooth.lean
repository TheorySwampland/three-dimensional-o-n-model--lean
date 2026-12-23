module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Local

/-! Terminal windows with a small potential. Their readings are small for every list of marks, and a mark before the terminal window makes the potential small once the mass of the window is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₀ φ ψ F : Space → ℝ}
  {α s ρ₀ ρ δ e m C₀ : ℝ} {l : List (Space → ℝ)} {σ : ∀ i, (M i).I → ℝ≥0∞}

/-- The unmarked local reading as a mean of the local legs. -/
theorem Medium.read_nil (M : Medium) (hκ : ∀ x, 0 ≤ κ x) (hf : ∀ x, 0 ≤ f x) :
    M.read (M.spot κ) [] f =
      ENNReal.ofReal ((∑ y, κ (M.place y) * M.one f M.q y) / M.volume) := by
  have hV := M.volume_pos
  have hU := M.unit_pos
  rw [Medium.read,load,mass_start]
  have h (a : M.I) : mass M.graph (Pi.single a 1) [] (leg M.graph (M.raw f)) M.q =
      leg M.graph (M.raw f) a M.q := by
    rw [mass,start,Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun z _ hz => by
      rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul,walk_nil]
    exact ENNReal.mul_div_cancel_right (Z_pos M.graph M.q).ne' (Z_top M.graph M.q)
  simp only [List.map_nil,h]
  rw [Finset.sum_div,ENNReal.ofReal_sum_of_nonneg fun y _ =>
    div_nonneg (mul_nonneg (hκ _) (M.one_nonneg hf _ y)) hV.le]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hl : leg M.graph (M.raw f) a M.q =
      ENNReal.ofReal (near M.graph M.q a (f ∘ M.place)) := by
    simp only [near,Function.comp_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (hf (M.place b)) (response_nonneg ..)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Medium.raw,← ENNReal.ofReal_mul (hf _),response_comm]
  rw [hl,Medium.spot,← ENNReal.ofReal_mul (div_nonneg (hκ _) (by positivity)),Medium.one]
  congr 1
  field_simp

/-- The limit of the unmarked local reading. -/
theorem Flat.plain (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hκ : Window κ ρ) (hf : Window f ρ) :
    Tendsto (fun i => (M i).read ((M i).spot κ) [] f) 𝒰
      (𝓝 (ENNReal.ofReal (∫ x, κ x * pot G f x))) := by
  simp only [fun i => (M i).read_nil hκ.nonneg hf.nonneg]
  refine ENNReal.tendsto_ofReal ?_
  have hw : Window (fun x => κ x * pot G f x) ρ :=
    Window.mul hκ (hG.pot_continuous hf.continuous (Window.compact hf)) (hG.pot_nonneg hf.nonneg)
  refine (hM.riemann _ hw).congr_dist ?_
  obtain ⟨B,hB,hb⟩ := Window.bounded hκ
  have hd := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hM.flat f f hf hf)
  have hd' := hd.const_mul B
  rw [ENNReal.toReal_zero,mul_zero] at hd'
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hd'
  have hV := (M i).volume_pos
  have hr : ((M i).drift G α ρ f f (M i).q).toReal =
      ∑ y ∈ (M i).within ρ, (M i).slip G α f f (M i).q y / (M i).volume := by
    rw [Medium.drift,ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun y _ =>
      ENNReal.toReal_ofReal (div_nonneg ((M i).slip_nonneg ..) hV.le)
  rw [Function.comp_apply,hr,Real.dist_eq,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hV,
    ← Finset.sum_div,mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hV.le
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hz (y : (M i).I) (hy : y ∉ (M i).within ρ) : |κ ((M i).place y) * pot G f ((M i).place y) -
      κ ((M i).place y) * (M i).one f (M i).q y| = 0 := by
    rw [hκ.outside _ (not_le.mp fun h => hy ((M i).mem_within.mpr h)),zero_mul,zero_mul,sub_zero,
      abs_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ((M i).within ρ)) fun y _ hy => hz y hy]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hκ.nonneg _),abs_sub_comm]
  exact mul_le_mul (hb _) (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) hB.le

/-- A terminal window with a small potential after at least one mark, for every list of weights below
the given windows. -/
theorem Start.fade (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hκ : Base κ ρ) (hl : Windows l ρ) (hψ : Window ψ ρ) (hF : Window F ρ) (hm : 0 ≤ m)
    (h : ∀ x, ‖x‖ ≤ ρ → pot G F x ≤ m * pot G κ x)
    {L : ∀ i, List ((M i).I → ℝ≥0∞)} (hL : ∀ i, (M i).Under (L i) l) :
    Below 𝒰 (fun i => (M i).tell (σ i) (L i ++ [(M i).mark ψ]) F)
      (fun i => ENNReal.ofReal m * (M i).tell (σ i) (L i ++ [(M i).mark ψ]) κ) := by
  have hs := (hσ.swap hM hG hα hκ hl hψ hF hL).1
  refine hs.trans (.of_le (.of_forall fun i => ?_))
  have hw := hκ.trade_window hG hψ hF.continuous (Window.compact hF) hF.nonneg
  have ht := (M i).tell_marks (σ := σ i) (A := L i) (B := []) (f := κ)
    (T := {()}) (S := ∅) (w := fun _ => trade G κ F ψ) (u := fun _ => ψ) (v := ψ) (c := m)
    (fun _ _ => hw.nonneg) (fun _ _ => hψ.nonneg) hψ.nonneg hm fun x => by
      simp only [Finset.sum_singleton,Finset.sum_empty,zero_add,trade]
      by_cases hx : ρ < ‖x‖
      · simp only [hψ.outside x hx,zero_mul,mul_zero,le_refl]
      · rw [mul_comm m]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hκ.pot_pos hG x)).mpr (h x (not_lt.mp hx)))
          (hψ.nonneg x)
  simp only [Finset.sum_singleton,Finset.sum_empty,zero_add] at ht
  exact ht

theorem Start.smooth (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hκ : Base κ ρ) (hl : Windows l ρ) (hψ : Window ψ ρ) (hF : Window F ρ) (hm : 0 ≤ m)
    (h : ∀ x, ‖x‖ ≤ ρ → pot G F x ≤ m * pot G κ x) :
    Below 𝒰 (fun i => (M i).read (σ i) (l ++ [ψ]) F)
      (fun i => ENNReal.ofReal m * (M i).read (σ i) (l ++ [ψ]) κ) := by
  have hs := hσ.fade hM hG hα hκ hl hψ hF hm h fun i => .refl (M i) l
  simp only [Medium.read,List.map_append,List.map_cons,List.map_nil]
  exact hs

/-- The same for local starts and every list. -/
theorem Local.smooth (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hκ₀ : Window κ₀ ρ) (hl : Windows l ρ) (hF : Window F ρ) (hm : 0 ≤ m)
    (h : ∀ x, ‖x‖ ≤ ρ → pot G F x ≤ m * pot G κ x) :
    Below 𝒰 (fun i => (M i).read ((M i).spot κ₀) l F)
      (fun i => ENNReal.ofReal m * (M i).read ((M i).spot κ₀) l κ) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l,ψ,rfl⟩
  · have h₁ := H.flat.plain hG hκ₀ hF
    have h₂ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal m) (H.flat.plain hG hκ₀ hκ.window)
      (.inr ENNReal.ofReal_ne_top)
    refine .of_tendsto h₁ h₂ ENNReal.ofReal_ne_top (by simp [ENNReal.mul_eq_top]) ?_
    rw [← ENNReal.ofReal_mul hm,← integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (integral_mono ?_ ?_ fun x => ?_)
    · exact Window.integrable (Window.mul hκ₀ (hG.pot_continuous hF.continuous (Window.compact hF))
        (hG.pot_nonneg hF.nonneg))
    · exact (Window.integrable (Window.mul hκ₀ (hG.pot_continuous hκ.window.continuous
        (Window.compact hκ.window)) (hG.pot_nonneg hκ.window.nonneg))).const_mul m
    · by_cases hx : ρ < ‖x‖
      · simp only [hκ₀.outside x hx,zero_mul,mul_zero,le_refl]
      · have := mul_le_mul_of_nonneg_left (h x (not_lt.mp hx)) (hκ₀.nonneg x)
        linarith only [this]
  · rw [List.concat_eq_append] at hl ⊢
    exact (H.start κ₀ hκ₀).smooth H.flat hG hα hκ (fun φ hφ => hl φ (List.mem_append_left _ hφ))
      (hl ψ (List.mem_append_right _ (List.mem_singleton_self ψ))) hF hm h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
