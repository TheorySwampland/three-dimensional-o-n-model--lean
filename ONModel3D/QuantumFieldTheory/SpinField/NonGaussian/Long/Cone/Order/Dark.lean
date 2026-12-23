module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Rare

/-! The mean time around the terminal site along chains whose first mark is at a heavy site. The exchange bounds it uniformly in the small window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ φ ψ Ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ η : ℝ} {l A B : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {K : ℝ≥0∞}

theorem Medium.pin_under (M : Medium) {σ : M.I → ℝ≥0∞} {A A' B B' : List (M.I → ℝ≥0∞)}
    (hA : List.Forall₂ (· ≤ ·) A A') (hB : List.Forall₂ (· ≤ ·) B B') (Ψ h : Space → ℝ) :
    M.pin σ A Ψ B h ≤ M.pin σ A' Ψ B' h :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_right
    (mass_under _ M.nonneg (List.rel_append hA (.cons le_rfl hB))) _

theorem forall_refl {K : Type*} [Preorder K] (L : List K) : List.Forall₂ (· ≤ ·) L L :=
  List.forall₂_same.mpr fun _ _ => le_rfl

/-- The first two places are part of the places before some mark. -/
theorem Medium.pin_inner (M : Medium) {σ : M.I → ℝ≥0∞} (w a : M.I → ℝ≥0∞) (N : List (M.I → ℝ≥0∞))
    (Ψ h : Space → ℝ) : M.pin σ [w] Ψ (a :: N) h + M.pin σ [] Ψ (w :: a :: N) h ≤
      ((inner (w :: a :: N)).map fun p => M.pin σ p.1 Ψ p.2 h).sum := by
  simp only [inner,List.map_cons,List.sum_cons]
  rw [add_comm,← add_assoc]
  exact le_self_add

theorem Medium.inner_under (M : Medium) {σ : M.I → ℝ≥0∞} {v w : M.I → ℝ≥0∞} (hv : v ≤ w)
    (N : List (M.I → ℝ≥0∞)) (Ψ h : Space → ℝ) :
    ((inner (v :: N)).map fun p => M.pin σ p.1 Ψ p.2 h).sum ≤
      ((inner (w :: N)).map fun p => M.pin σ p.1 Ψ p.2 h).sum := by
  simp only [inner,List.map_cons,List.sum_cons,List.map_map]
  refine add_le_add (M.pin_under .nil (.cons hv (forall_refl N)) Ψ h) (List.sum_le_sum fun p _ => ?_)
  exact M.pin_under (.cons hv (forall_refl p.1)) (forall_refl p.2) Ψ h

/-- The heavy part of the first mark, uniformly in the small window. -/
theorem Start.miss_dark (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hφ : Window φ ρ₀) (hl : Windows l ρ₀) (hh : Window h ρ₀)
    (h₀ : ρ₀ < s) (h₁ : s < ρ₁) (h₂ : ρ₁ < ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ Ψ, δ ≤ δ₁ → ρ₀ + δ ≤ s → Focus G C₀ Ψ δ →
      Below 𝒰 (fun i => (M i).miss (σ i) ((M i).dark (σ i) κ ρ₁ K φ :: l.map (M i).mark) Ψ h
        (ENNReal.ofReal α)) fun _ => ε := by
  have k₁ : ρ₀ ≤ ρ := ((h₀.trans h₁).trans h₂).le
  have hκ' := hκ.mono h₂.le
  have hcut := cut_window (h₁.trans h₂)
  have hφρ := Window.mono hφ k₁
  have hhρ := Window.mono hh k₁
  have hlρ := hl.mono k₁
  have hA : ENNReal.ofReal α + 1 ≠ ⊤ := by simp
  set e := ε/4/(ENNReal.ofReal α + 1)
  have hε₄ : ε/4 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε,by simp⟩
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε₄,hA⟩
  have heα : (ENNReal.ofReal α + 1) * e = ε/4 := ENNReal.mul_div_cancel (by simp) hA
  have he₁ : e ≤ ε/4 := by
    rw [← heα]
    exact le_mul_of_one_le_left' le_add_self
  have he₂ : ENNReal.ofReal α * e ≤ ε/4 := by
    rw [← heα]
    exact mul_le_mul_left le_self_add _
  obtain ⟨K₁,hK₁,hk₁⟩ := hσ.dark_small hκ'.window h₂ hlρ hφρ hhρ he
  obtain ⟨K₂,hK₂,hk₂⟩ := hσ.dark_small hκ'.window h₂
    (hlρ.append (.single (hκ'.ratio_window hG hhρ))) hφρ hκ'.window he
  obtain ⟨K₃,hK₃,hk₃⟩ := hσ.dark_small hκ'.window h₂
    (hlρ.append (.single (hκ'.ratio_window hG hcut))) hφρ hκ'.window he
  have hK : K₁+K₂+K₃ ≠ ⊤ := by simp [hK₁,hK₂,hK₃]
  obtain ⟨δ₂,hδ₂,hsc,ho⟩ := fine_scale hh h₀ (half_pos (one_pos (α := ℝ)))
  obtain ⟨δ₃,hδ₃,hr⟩ := hσ.rare H hG hα hκ (l := φ :: l)
    (Windows.append (l := [φ]) (.single hφ) hl) hh h₀ h₁ h₂ e he
  refine ⟨K₁+K₂+K₃,hK,min δ₂ δ₃,lt_min hδ₂ hδ₃,fun δ Ψ hδ hδs hΨ => ?_⟩
  have hun (i) : (M i).Under ((M i).dark (σ i) κ ρ₁ (K₁+K₂+K₃) φ :: l.map (M i).mark) (φ :: l) :=
    .cons ((M i).dark_le _) (forall_refl _)
  have hlast := (hσ.last H.flat hG hα hκ' (Windows.append (l := [φ]) (.single hφρ) hlρ) hh hδs
    (h₁.trans h₂) hΨ (half_pos one_pos)
    (fun x y hxy => ho x y (hxy.trans (hδ.trans (min_le_left _ _)))) hun).1
  have hrare := hr δ Ψ (hδ.trans (min_le_right _ _)) hδs hΨ
  have b₁ := hk₁ _ (le_self_add.trans le_self_add) hK
  have b₂ := hk₂ _ (le_add_self.trans le_self_add) hK
  have b₃ := hk₃ _ le_add_self hK
  have hsum : Below 𝒰 (fun i => ((inner ((M i).dark (σ i) κ ρ₁ (K₁+K₂+K₃) φ ::
      l.map (M i).mark)).map fun p => (M i).pin (σ i) p.1 Ψ p.2 h).sum +
        (M i).pin (σ i) ((M i).dark (σ i) κ ρ₁ (K₁+K₂+K₃) φ :: l.map (M i).mark) Ψ [] h +
        ENNReal.ofReal α * (M i).tell (σ i)
          ((M i).dark (σ i) κ ρ₁ (K₁+K₂+K₃) φ :: l.map (M i).mark) h) fun _ => ε := by
    refine Below.trans (((Below.trans (.of_le (.of_forall fun i => ?_)) hrare).add
      (hlast.trans (.of_le (b := fun _ => e + e) ?_))).add (.of_le (b := fun _ =>
        ENNReal.ofReal α * e) ?_)) (.of_le (.of_forall fun _ => ?_))
    · exact (M i).inner_under ((M i).dark_le _) _ Ψ h
    · filter_upwards [b₂,b₃] with i hi hj
      simp only [List.map_append,List.map_cons,List.map_nil] at hi hj
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),ENNReal.ofReal_one,one_mul]
      exact add_le_add hi hj
    · filter_upwards [b₁] with i hi
      exact mul_le_mul_right hi _
    · calc e + (e + e) + ENNReal.ofReal α * e ≤ ε/4 + (ε/4 + ε/4) + ε/4 := by gcongr
        _ = 4 * (ε/4) := by ring
        _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)
  refine Below.trans (.of_le (.of_forall fun i => ?_)) hsum
  rw [← (M i).watch_total,Medium.tell,load_end,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_left_comm (ENNReal.ofReal α),← mul_add]
  refine mul_le_mul_right ?_ _
  have hf := final_scale (M i).graph (σ := σ i) (τ := Pi.single b 1) (q := (M i).q)
    (l := (M i).dark (σ i) κ ρ₁ (K₁+K₂+K₃) φ :: l.map (M i).mark) (X := fun _ => 1)
    measurable_const (ENNReal.ofReal α)
  simp only [mul_one,final_one _ (M i).nonneg] at hf
  rw [← hf,← final_add _ ((M i).measurable_watch Ψ b)]
  exact final_mono _ (M i).nonneg fun r _ _ => gap_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
