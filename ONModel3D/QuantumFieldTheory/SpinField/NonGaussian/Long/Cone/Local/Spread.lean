module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Second
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Result

/-! The shells around the terminal site. For a focused window at a small scale the time around the terminal site is close to the constant in mean square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Forked belt)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t ρ ρ₀ : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {S : ℕ → Arrival}


/-- A nonzero window in the shell of the distant legs. -/
theorem exists_distant (ht : 0 < t) : ∃ b : Point 2 → ℝ, Continuous b ∧ 0 ≤ b ∧ (∀ q, b q ≠ 0 → q ∈ belt t (64*t)) ∧ b ≠ 0 := by
  let c : Point 2 := fun _ => 6*t
  have hc : ‖c‖ = 6*t := by simp only [c]; rw [pi_norm_const,Real.norm_of_nonneg (by positivity)]
  refine ⟨fun q => max 0 (t-‖q-c‖),by fun_prop,fun q => le_max_left _ _,fun q hq => ?_,fun h => ?_⟩
  · have h₁ : ‖q-c‖ < t := by
      by_contra hn
      exact hq (max_eq_left (by linarith only [not_lt.mp hn]))
    have h₂ := norm_sub_norm_le c q
    have h₃ := norm_sub_norm_le q c
    rw [norm_sub_rev] at h₂
    exact ⟨by linarith only [h₁,h₂,hc,ht],by linarith only [h₁,h₃,hc,ht]⟩
  · have := congrFun h c
    simp only [sub_self,norm_zero,sub_zero,Pi.zero_apply] at this
    rw [max_eq_right ht.le] at this
    exact ht.ne' this

/-- The time around the terminal site is close to the constant in mean square. -/
theorem shells_bound (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 < α)
    (hT : Forked ν 𝒰 v α) {r : Demand} (hr : r.Ample) (hE : Easy hj.free v 𝒰 r) (hρn : 0 ≤ ρ₀) (hρ : ρ₀ < ρ) :
    ∃ C₀ : ℝ, ∀ (S : ℕ → Arrival) (_ : ∀ i, (S i).Wide (Faithful ν) (v i)) (hq : ∀ i, 0 ≤ (S i).q) (_ : ∀ i, (S i).q ≤ 1)
      (_ : ∀ ρ₁, ρ₁ < ρ → Sparse 𝒰 (media hj.free v S hq) ρ₁ ρ) (_ : Flat 𝒰 (media hj.free v S hq) (clean (green ν v)) α ρ)
      (_ : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v S hq) ρ fun i => (media hj.free v S hq i).spot κ),
        Shells 𝒰 (media hj.free v S hq) (clean (green ν v)) C₀ α ρ₀ ρ := by
  have hη := W.pos
  have hη' := W.small
  let G := clean (green ν v)
  have hG : Regular G := regular hj hη hη'
  let ρ₁ := (ρ₀+ρ)/2
  have hρ₀ : ρ₀ < ρ₁ := by simp only [ρ₁]; linarith only [hρ]
  have hρ₁ : ρ₁ < ρ := by simp only [ρ₁]; linarith only [hρ]
  let t := ρ₁+1
  have ht : 0 < t := by simp only [t]; linarith only [hρ₀,hρn]
  obtain ⟨b,hb,hb₀,hbs,hbn⟩ := exists_distant ht
  obtain ⟨C₀,_,hfocus⟩ := exists_focus W hj h𝒰 hT hα ht hb hb₀ hbs hbn
  refine ⟨C₀,fun S hwd hq hQ hsp FM SM κ h hκ hh δ hδ ε hε => ?_⟩
  let N := media hj.free v S hq
  obtain ⟨e,he,hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨ε.toReal,ENNReal.toReal_pos hε ht,(ENNReal.ofReal_toReal ht).le⟩
  have hhρ := Order.Window.mono hh hρ.le
  obtain ⟨κ₀,hκ₀⟩ := exists_base (hρn.trans_lt hρ)
  let I := ∫ x, h x*pot G κ x
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hh.nonneg x) (hG.pot_nonneg hκ.nonneg x)
  let w := ratio G κ₀ (cut ρ₁ ρ)
  have hw : Window w ρ := hκ₀.ratio_window hG (cut_window hρ₁)
  let Λ := ∫ x, w x*(α*pot G κ x*pot G κ₀ x)
  have hΛ : 0 ≤ Λ := integral_nonneg fun x => mul_nonneg (hw.nonneg x) (mul_nonneg (mul_nonneg hα.le (hG.pot_nonneg hκ.nonneg x)) (hG.pot_nonneg hκ₀.window.nonneg x))
  -- the tolerances
  let θ := e/(8*(1+α+α^2))
  have hθ : 0 < θ := by positivity
  have hθe : (1+α+α^2)*(8*θ) = e := by simp only [θ]; field_simp
  let e₁ := θ/(2*(Λ+1))
  have he₁ : 0 < e₁ := by positivity
  have he₁Λ : 2*e₁*(Λ+1) = θ := by simp only [e₁]; field_simp
  obtain ⟨δ',hδ',hδs,ho⟩ := fine_scale hh hρ₀ he₁
  obtain ⟨δ₁,hδ₁,ε₀,hε₀,hupper⟩ := twice_upper hj h𝒰 W hα hT hr hE hwd hq hQ (hsp ρ₁ hρ₁) FM SM hκ hh hρn hρ₀ hρ₁ ht (by simp only [t]; linarith only)
    hb hb₀ hbs hbn hθ
  let δ₂ := min δ (min δ' δ₁)
  have hδ₂ : 0 < δ₂ := lt_min hδ (lt_min hδ' hδ₁)
  obtain ⟨Ψ,hΨ,hΨr,hΨd⟩ := hfocus δ₂ hδ₂ ε₀ hε₀
  have shrink {δ₃ : ℝ} (hd : δ₂ ≤ δ₃) : Focus G C₀ Ψ δ₃ := ⟨Order.Window.mono hΨ.window hd,hΨ.unit,hΨ.cap⟩
  refine ⟨Ψ,shrink (min_le_left _ _),?_⟩
  have m₂ := hupper Ψ (Order.Window.mono hΨ.window ((min_le_right _ _).trans (min_le_right _ _))) hΨr hΨd
  have hδ₂' : δ₂ ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
  -- the first moment
  have m₁ := ((SM κ hκ).last FM hG hα.le hκ₀ (l := []) (fun _ h => absurd h List.not_mem_nil) hh hδs hρ₁ (shrink hδ₂') he₁ ho
    (L := fun _ => []) fun i => .refl (N i) []).2
  have hrw : Window (ratio G κ₀ h) ρ := hκ₀.ratio_window hG hhρ
  have l₁ := flat_mark FM hG hα.le hκ hrw hκ₀.window
  have eI : ∫ x, ratio G κ₀ h x*(α*pot G κ x*pot G κ₀ x) = α*I := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := (hκ₀.pot_pos hG x).ne'
    change h x/pot G κ₀ x*(α*pot G κ x*pot G κ₀ x) = α*(h x*pot G κ x)
    field_simp
  rw [eI] at l₁
  have l₂ := flat_mark FM hG hα.le hκ hw hκ₀.window
  have m₀ : Below 𝒰 (fun i => (N i).read ((N i).spot κ) [] h) fun _ => ENNReal.ofReal I := by
    have h₁ := FM.plain hG hκ hhρ
    rw [pot_adjoint FM hG hκ hhρ] at h₁
    exact .of_tendsto h₁ tendsto_const_nhds ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top le_rfl
  have low : Below 𝒰 (fun _ => ENNReal.ofReal (α*I)) fun i => (N i).read ((N i).spot κ) [ratio G κ₀ h] κ₀ :=
    .of_tendsto tendsto_const_nhds l₁ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top le_rfl
  have hθ' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  have hlt : ENNReal.ofReal Λ < ENNReal.ofReal (Λ+1) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one Λ)
  filter_upwards [m₂ _ hθ',m₁ _ hθ',m₀ _ hθ',low _ hθ',l₂.eventually (gt_mem_nhds hlt)] with i i₁ i₂ i₃ i₄ i₅
  refine le_trans ?_ hee
  let a := ENNReal.ofReal α
  have id := spread_moment (N i) ((N i).spot κ) Ψ h (a := a) ENNReal.ofReal_ne_top
  let P := (N i).pin ((N i).spot κ) [] Ψ [] h
  have hP : ENNReal.ofReal (α*I) ≤ P+ENNReal.ofReal (3*θ) := by
    have h₁ : ENNReal.ofReal (2*e₁)*(N i).read ((N i).spot κ) [w] κ₀ ≤ ENNReal.ofReal θ := by
      refine (mul_le_mul_right i₅.le _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),he₁Λ]
    refine i₄.trans ((add_le_add_left i₂ _).trans ?_)
    refine (add_le_add_left (add_le_add_left (add_le_add_right h₁ _) _) _).trans_eq ?_
    rw [add_assoc,add_assoc,← ENNReal.ofReal_add hθ.le hθ.le,← ENNReal.ofReal_add hθ.le (by positivity)]
    congr 2
    ring
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have e2 : 2*a = ENNReal.ofReal (2*α) := by rw [h2,ENNReal.ofReal_mul zero_le_two]
  have ea : a*a = ENNReal.ofReal (α^2) := by rw [← ENNReal.ofReal_mul hα.le,sq]
  have key : (N i).spread ((N i).spot κ) Ψ h a+ENNReal.ofReal (2*α^2*I) ≤ ENNReal.ofReal e+ENNReal.ofReal (2*α^2*I) := by
    have k₁ : ENNReal.ofReal (2*α^2*I) ≤ 2*a*P+ENNReal.ofReal (6*α*θ) := by
      have := mul_le_mul_right hP (2*a)
      rw [mul_add,e2,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← e2] at this
      refine (le_of_eq (by congr 1; ring)).trans (this.trans (le_of_eq (by congr 2; ring)))
    refine (add_le_add_right k₁ _).trans ?_
    rw [← add_assoc,id]
    have k₂ : a*a*(N i).read ((N i).spot κ) [] h ≤ ENNReal.ofReal (α^2*(I+θ)) := by
      rw [ea,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hI hθ.le]
      exact mul_le_mul_right i₃ _
    refine (add_le_add_left (add_le_add i₁ k₂) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hθ.le,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add he.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change α^2*I+θ+θ+α^2*(I+θ)+6*α*θ ≤ e+2*α^2*I
    have p₁ : 0 ≤ α*θ := by positivity
    have p₂ : 0 ≤ α^2*θ := by positivity
    have p₃ : e = 8*θ+8*(α*θ)+8*(α^2*θ) := by rw [← hθe]; ring
    linarith only [p₁,p₂,p₃,hθ]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp key

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
