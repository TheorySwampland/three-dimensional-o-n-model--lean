module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Support
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Engine

/-! The coarse coordinates have exponential moments at the scales of their cells and layers.
See non-gaussianity/positive/coarse.md, the exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem exp_scale_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : Tame F) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (h : ∫ ω, Real.exp (|F ω| / s) ∂μ ≤ 4) : ∫ ω, Real.exp (|F ω| / t) ∂μ ≤ 4 :=
  (integral_mono (tame_exp_abs hF t).integrable (tame_exp_abs hF s).integrable fun _ =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) hs hst)).trans h

/-- The thickness of a layer, at least one site. -/
def thick (R : ℕ) (width : ℝ) : ℝ := max width (1/R)

/-- The coarse coordinates as linear functions of the signals. -/
theorem coarse_coordinate {R : ℕ} {S : Finset Site} {I : Type} [Fintype I] (vec : I → ↥S → ℝ) :
    coarse i j ν R vec =
      coordinate (signal i j S) fun a x => vec a x / Real.sqrt (unit i j ν R) := by
  funext a σ
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [scaled, signal]
  ring

theorem coarse_scaled (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R => 1 ≤ R ∧ ∀ s w : ℝ, s ≤ 1 → w ≤ 1 →
      ∀ (k : ℕ) (A ε : ℝ) (B : ℕ) (I : Type) [Fintype I] (vec : I → ↥(slab s w R) → ℝ)
        (layer : I → Fin B) (width side : Fin B → ℝ), 1 ≤ A →
          Coarse (slab s w R) R k A ε B I vec layer width side →
            Scaled (signal i j _) ν.toMeasure layer
              (fun a x => vec a x / Real.sqrt (unit i j ν R))
              (fun l => C * Real.sqrt (side l ^ (1 - 2 * η)))
              (fun l => C * A * Real.sqrt (thick R (width l) * side l ^ (-(3:ℝ)) * A *
                thick R (width l) ^ (1 - 2 * η))) C := by
  classical
  obtain ⟨C₁, hC₁, R₀, hR₀⟩ := form_support h hη hη' C₀
  refine ⟨max 1 (32 * √(6 * C₁)), le_max_left _ _, R₀, fun R hR hrec => ?_⟩
  obtain ⟨h1, h4, hform⟩ := hR₀ R hR hrec
  refine ⟨h1, fun s w hs hw k A ε B I _ vec layer width side hA hc => ?_⟩
  set C := max 1 (32 * √(6 * C₁)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : 32 * √(6 * C₁) ≤ C := le_max_right _ _
  set Y := unit i j ν R with hY
  have hY0 : 0 < Y := by linarith
  have hYs : √Y ^ 2 = Y := Real.sq_sqrt hY0.le
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast h1
  have hRi : 0 < 1 / (R:ℝ) := by positivity
  have hRi1 : 1 / (R:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR1
  have hside (l : Fin B) : 0 < side l := hRi.trans_le (hc.side_ge l).1
  have hside1 (l : Fin B) : side l ≤ 1 := (hc.side_le l).trans (max_le hRi1 (hc.width_le l))
  have hth (l : Fin B) : 0 < thick R (width l) := hRi.trans_le (le_max_right _ _)
  have he0 : 0 ≤ 1 - 2 * η := by linarith
  have hq := signal_bounded h (slab s w R)
  have hvec (a : I) : ∑ x, |vec a x / √Y| ^ 2 = 1 / Y := by
    simp only [sq_abs, div_pow, hYs]
    rw [← Finset.sum_div, hc.unit a]
  refine ⟨fun l => ⟨?_, ?_⟩, fun l => ?_, fun l => ?_, fun a => ?_⟩
  · have := Real.rpow_pos_of_pos (hside l) (1 - 2 * η)
    positivity
  · have h5 := Real.rpow_pos_of_pos (hth l) (1 - 2 * η)
    have h6 := Real.rpow_pos_of_pos (hside l) (-(3:ℝ))
    have h7 := hth l
    positivity
  · refine mul_le_of_le_one_right (by linarith) (Real.sqrt_le_one.mpr ?_)
    exact Real.rpow_le_one (hside l).le (hside1 l) he0
  · -- the sum of the absolute values in one layer
    set W := thick R (width l) with hW
    have hW0 := hth l
    let v (x : ↥(slab s w R)) : ℝ := ∑ a : {a // layer a = l}, |vec a x / √Y|
    have hv0 (x) : 0 ≤ v x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h5 (σ : SpinConfiguration N) : Screen.absolute (signal i j _)
        (fun a : {a // layer a = l} => fun x => vec a x / √Y) σ = ∑ x, v x * signal i j _ x σ := by
      rw [Screen.absolute, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    have hr1 : 1 / (R:ℝ) ≤ min 1 (A * W) :=
      le_min hRi1 ((le_max_right _ _).trans (le_mul_of_one_le_left hW0.le hA))
    have hvn (x) (hx : v x ≠ 0) : ∃ a, layer a = l ∧ vec a x ≠ 0 := by
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact ⟨a, a.2, fun h => ha (by rw [h]; simp)⟩
    have h6 := hform s w hs hw (min 1 (A * W)) hr1 (min_le_left _ _) v fun x y hx hy => by
      obtain ⟨t, ht⟩ := hc.thin l
      obtain ⟨a, ha, hax⟩ := hvn x hx
      obtain ⟨b, hb, hby⟩ := hvn y hy
      have a1 := ht a ha x hax
      have a2 := ht b hb y hby
      have a3 := (Finset.mem_filter.mp x.2).2
      have a4 := (Finset.mem_filter.mp y.2).2
      have a5 : (0:ℝ) < x.val 0 := by exact_mod_cast a3.1
      have a6 : (0:ℝ) < y.val 0 := by exact_mod_cast a4.1
      have a7 : w * R ≤ R := mul_le_of_le_one_left (by linarith) hw
      have a8 : A * (width l * R) ≤ A * W * R := by
        rw [mul_assoc]
        have : width l ≤ W := le_max_left _ _
        gcongr
      rw [min_mul_of_nonneg _ _ (by linarith), one_mul]
      refine le_min ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith [a3.2.1, a4.2.1]
    have h7 : ∑ x, v x ^ 2 ≤ A * (A * W * side l ^ (-(3:ℝ))) / Y := by
      have b1 (x) : v x ^ 2 ≤ A * ∑ a : {a // layer a = l}, |vec a x / √Y| ^ 2 := by
        let T := univ.filter fun a : {a // layer a = l} => vec a x ≠ 0
        have b2 : v x = ∑ a ∈ T, |vec a x / √Y| := by
          refine (Finset.sum_subset (Finset.subset_univ T) fun a _ ha => ?_).symm
          have : vec a x = 0 := by simpa [T] using ha
          simp [this]
        have b3 : (#T : ℝ) ≤ A := by
          refine le_trans ?_ (hc.overlap x l)
          have b4 : #T = #(T.map (Function.Embedding.subtype _)) := (Finset.card_map _).symm
          rw [b4]
          refine Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_)
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
          exact Finset.mem_filter.mpr ⟨mem_univ _, b.2, (Finset.mem_filter.mp hb).2⟩
        rw [b2]
        refine (sq_sum_le_card_mul_sum_sq).trans ?_
        refine mul_le_mul b3 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun _ _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
      refine (Finset.sum_le_sum fun x _ => b1 x).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      simp only [hvec]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hY0.le
      have b5 := hc.count l
      have b6 : (#(univ : Finset {a // layer a = l}) : ℝ) = #(univ.filter fun a => layer a = l) := by
        rw [Finset.card_univ, Fintype.card_subtype]
      rw [b6]
      refine b5.trans ?_
      have b7 : width l ≤ W := le_max_left _ _
      have b8 := (Real.rpow_pos_of_pos (hside l) (-(3:ℝ))).le
      gcongr
    have h8 : (min 1 (A * W)) ^ (1 - 2 * η) ≤ A * W ^ (1 - 2 * η) := by
      refine (Real.rpow_le_rpow (hRi.le.trans hr1) (min_le_right _ _) he0).trans ?_
      rw [Real.mul_rpow (by linarith) hW0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hW0.le _)
      simpa using Real.rpow_le_rpow_of_exponent_le hA (by linarith : 1 - 2 * η ≤ 1)
    set M := C₁ * (A ^ 2 * (W * side l ^ (-(3:ℝ)) * A * W ^ (1 - 2 * η))) with hM
    have hp1 := Real.rpow_pos_of_pos hW0 (1 - 2 * η)
    have hp2 := Real.rpow_pos_of_pos (hside l) (-(3:ℝ))
    have hM0 : 0 < M := by positivity
    have h9 : form ν i j _ v ≤ M := by
      refine h6.trans ?_
      have c1 : 0 ≤ C₁ * Y := by positivity
      calc _ ≤ C₁ * Y * (A * W ^ (1 - 2 * η)) * (A * (A * W * side l ^ (-(3:ℝ))) / Y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h8 c1) h7
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = M := by rw [hM]; field_simp
    have h10 := exp_positive h hv0 hM0 h9
    simp only [h5]
    refine exp_scale_mono (tame_sum _ fun x _ => (tame_const _).mul (tame_signal hq x))
      (by positivity) ?_ h10
    have h11 : √(6 * M) = √(6 * C₁) * (A * √(W * side l ^ (-(3:ℝ)) * A * W ^ (1 - 2 * η))) := by
      rw [hM, ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 6 * C₁),
        Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq (by linarith)]
    rw [h11]
    have h12 : 0 ≤ A * √(W * side l ^ (-(3:ℝ)) * A * W ^ (1 - 2 * η)) := by positivity
    have h13 : 0 ≤ √(6 * C₁) := Real.sqrt_nonneg _
    have h14 := mul_le_mul_of_nonneg_right hC2 h12
    nlinarith [mul_nonneg h13 h12]
  · -- a single coordinate
    set l := layer a
    have h5 := hform s w hs hw (side l) (hc.side_ge l).1 (hside1 l) (fun x => |vec a x / √Y|)
      fun x y hx hy => by
        obtain ⟨z, hz⟩ := hc.cell a
        have a1 := hz x (fun h => hx (by simp [h])) 0
        have a2 := hz y (fun h => hy (by simp [h])) 0
        rw [abs_le]
        constructor <;> linarith
    rw [hvec a] at h5
    have hp := Real.rpow_pos_of_pos (hside l) (1 - 2 * η)
    have h6 : form ν i j _ (fun x => |vec a x / √Y|) ≤ C₁ * side l ^ (1 - 2 * η) := by
      refine h5.trans_eq ?_
      field_simp
    have h7 := exp_signed h (by positivity) h6
    refine exp_scale_mono (tame_coordinate hq _ a) (by positivity) ?_ h7
    rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 6 * C₁), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
