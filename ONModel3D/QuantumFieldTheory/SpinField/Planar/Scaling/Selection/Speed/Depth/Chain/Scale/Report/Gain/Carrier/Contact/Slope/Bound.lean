module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Potentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The root gradient of the averaged reading given all letters is at
most a constant which depends on the floor of the letters only. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Filter
open scoped Topology

/-- Corner combinations without the reading have common moments. -/
private theorem bare_moment {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∃ G : ℕ → Fin 3 → Ω → ℝ, (∀ L, 1 ≤ L → ∀ j, Supported (9*(2*L+1)) (G L j)) ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ, 1 ≤ M ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (_ : Reported ν p P κ δ), δ ≤ δ₀ → 1 ≤ L →
        ∀ R : ℕ, 1 ≤ R →
          (∫ q, |lift (rung P (fun σ => level ν L (G L) σ + centred ν L σ) R) q|^k ∂joint (reader P) ν) ≤ M := by
  obtain ⟨δ₀,hδ₀,hl⟩ := ladder hν
  obtain ⟨C₃,hC₃,hcell⟩ := slack_cell hν
  choose G hG hT using hcell
  let G' (L : ℕ) : Fin 3 → Ω → ℝ := if h : 1 ≤ L then G L h else fun _ _ => 0
  have hG' (L : ℕ) (h : 1 ≤ L) : G' L = G L h := dite_eq_left h
  refine ⟨δ₀,hδ₀,G',fun L h j => by rw [hG' L h]; exact hG L h j,?_⟩
  intro κ hκ hκ' k hk
  obtain ⟨C₁,hC₁,d,hd,h₁⟩ := hl k (by omega) κ hκ hκ'
  let Q := C₁ + 64*|Real.log κ| + C₃ k
  have hC₃' := hC₃ k
  refine ⟨max 1 (Q^k),le_max_left _ _,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL R hR
  let F (R : ℕ) := fun x : Site → A => cut P x 0 fun _ => (R:ℤ)
  let f₁ := fun (x : Site → A) (σ : Ω) => F R x σ - F 1 x σ
  let f₂ := fun (x : Site → A) (σ : Ω) => F 1 x σ - cell L σ
  let f₃ := fun σ : Ω => cell L σ - reading L σ - flux (2*L+1) (G' L) σ
  have hF (R : ℕ) : Local R (F R) := local_cut hκ h.floor hκ' fun j => ⟨by simp,le_rfl⟩
  have hs := supported_reading L
  have hf₁ : Local R f₁ := (hF R).sub ((hF 1).mono hR)
  have ht₃ : Tame ν.toMeasure C₃ f₃ := by
    have := hT L hL
    rwa [← hG' L hL] at this
  have hcm : Measurable (cell L) := by
    have h₂ : Measurable fun σ => f₃ σ + (reading L σ + flux (2*L+1) (G' L) σ) := by
      refine ht₃.measurable.add (hs.measurable.add ?_)
      unfold flux
      refine Finset.measurable_sum _ fun j _ => ?_
      have hm : Measurable (G' L j) := by
        rw [hG' L hL]
        exact (hG L hL j).measurable
      exact (hm.comp (continuous_shift _).measurable).sub hm
    have he : cell L = fun σ => f₃ σ + (reading L σ + flux (2*L+1) (G' L) σ) := funext fun σ => by
      simp only [f₃]
      ring
    rwa [he]
  have hb₂ (x : Site → A) (σ : Ω) : |f₂ x σ| ≤ 64*|Real.log κ| := by
    have := cut_cell hκ h.floor hκ' x σ
    simpa only [f₂,F,Nat.cast_one] using this
  have hf₂ : Local 1 f₂ :=
    ⟨fun hw => funext fun σ => by simp only [f₂,(hF 1).letters hw],
      fun w => ((hF 1).measurable w).sub hcm,_,hb₂⟩
  obtain ⟨B₃,hB₃⟩ := ht₃.bounded
  have hf₃ := local_spins (A := A) ht₃.measurable hB₃
  have e₁ : extent P ν k f₁ ≤ C₁ := by
    have h₂ := h₁ h hδ 0 (R:ℤ) 1 R le_rfl hR
    rw [cap_full (fun j => by simp),cap_free (fun j => by simpa using hR)] at h₂
    have hc : (fun j : Fin 3 => (0:Site) j + ((1:ℕ):ℤ)) = fun _ => ((1:ℕ):ℤ) := funext fun j => by simp
    rw [hc] at h₂
    refine h₂.trans (mul_le_of_le_one_right hC₁.le (Real.exp_le_one_iff.mpr ?_))
    push_cast
    linarith only [hd]
  have e₂ : extent P ν k f₂ ≤ 64*|Real.log κ| := extent_bounded hf₂ hb₂ (by omega)
  have e₃ : extent P ν k (fun _ : Site → A => f₃) ≤ C₃ k := by
    rw [extent_spins ht₃.measurable]
    exact ht₃.size k hk
  have hr : rung P (fun σ => level ν L (G' L) σ + centred ν L σ) R = fun x σ => f₁ x σ + (f₂ x σ + f₃ σ) :=
    funext fun x => funext fun σ => by
      simp only [rung,level,centred,f₁,f₂,f₃,F]
      ring
  have hloc : Local (R+1) (rung P (fun σ => level ν L (G' L) σ + centred ν L σ) R) := by
    rw [hr]
    exact (hf₁.mono (Nat.le_succ R)).add ((hf₂.mono (by omega)).add (hf₃.mono (Nat.zero_le _)))
  rw [← extent_power hloc (show 0 < k by omega)]
  refine le_trans (pow_le_pow_left₀ extent_nonneg ?_ k) (le_max_right _ _)
  rw [hr]
  refine (extent_add hf₁ hk).trans ?_
  have a₁ := extent_add (P := P) (ν := ν) (G := fun _ σ => f₃ σ) hf₂ hk
  unfold Q
  linarith only [a₁,e₁,e₂,e₃]

/-- The bound does not depend on the size of the reading. -/
theorem slope_bound {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ), δ ≤ δ₀ → 1 ≤ L →
      ∀ hh : Homogeneous p,
        ‖Carrier.gradient hh (canon h.entries_pos (h.vector fun _ => centred ν L)) 0‖ ≤ C := by
  obtain ⟨δ₁,hδ₁,G,hG,hmom⟩ := bare_moment hν
  obtain ⟨δ₂,hδ₂,hbud⟩ := budget hν
  obtain ⟨δ₃,hδ₃,hgau⟩ := gauge hν
  obtain ⟨δ₄,hδ₄,hcl⟩ := climb hν
  obtain ⟨δ₅,hδ₅,him⟩ := image_budget hν
  refine ⟨min (min δ₁ δ₂) (min δ₃ (min δ₄ δ₅)),by positivity,?_⟩
  intro κ hκ hκ'
  obtain ⟨M,hM,h₁⟩ := hmom κ hκ hκ' 4 (by norm_num)
  obtain ⟨d₀,hd₀,D₀,hD₀,h₂⟩ := hbud κ hκ hκ' 1 one_pos 10 M hM
  obtain ⟨C,hC,h₃⟩ := gradient_budget hd₀
  refine ⟨2*|Real.log κ| + C*D₀,by positivity,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL hh
  simp only [le_min_iff] at hδ
  obtain ⟨⟨e₁,e₂⟩,e₃,e₄,e₅⟩ := hδ
  let J := level ν L (G L)
  let X := centred ν L
  have hX : Supported (10*(2*L+1)) X := (supported_centred ν L).mono (Nat.mul_le_mul_right _ (by norm_num))
  have hJ : Supported (10*(2*L+1)) J := supported_level (hG L hL)
  let J₁ : Ω → ℝ := fun σ => J σ + X σ
  have hJ₁ : Centered L 10 fun _ : Site → A => J₁ := supported_centered (hJ.add hX)
  obtain ⟨V₁,hV₁⟩ := (hcl κ hκ hκ').1 h e₄ hJ₁
  have b₁ : Decays p 2 d₀ D₀ (canon h.entries_pos V₁) := h₂ h e₂ hJ₁ hV₁ (h₁ h e₁ hL)
  let W := h.vector fun _ => X
  obtain ⟨d₁,hd₁,h₄⟩ := him 1 one_pos
  obtain ⟨D₁,_,h₅⟩ := h₄ 10 (max 1 (∫ σ, |X σ|^4 ∂ν.toMeasure)) (le_max_left _ _)
  have b₂ : Decays p 2 d₁ D₁ (canon h.entries_pos W) := h₅ h e₅ hX (le_max_right _ _)
  obtain ⟨c,hc,D,b₃⟩ := decays_add h.entries_pos hd₀ hd₁ b₁ b₂
  have hV : Tendsto (fun R => h.vector (rung P J R)) atTop (𝓝 (V₁+W)) := by
    refine (hV₁.add_const W).congr fun R => ?_
    have l₁ : Local (R+1+10) (rung P J₁ R) := (centered_rung h hJ₁ R).toLocal
    have l₂ : Local (R+1+10) fun _ : Site → A => X :=
      (supported_centered hX).toLocal.mono (by omega)
    rw [← h.vector_add l₁ l₂]
    congr 1
    funext x σ
    simp only [rung,J₁]
    ring
  have hpot : Potential hh (canon h.entries_pos (V₁+W)) := hgau h e₃ hh _ (hG L hL) hc hV b₃
  have g₁ := potential_bound hκ (reported_lower h) hh hpot
  rw [gradient_add h.entries_pos hh hd₀ hd₁ hc b₁ b₂ b₃] at g₁
  have g₂ := h₃ hh hD₀ b₁
  have g₃ := norm_sub_le (Carrier.gradient hh (canon h.entries_pos V₁) 0 +
    Carrier.gradient hh (canon h.entries_pos W) 0) (Carrier.gradient hh (canon h.entries_pos V₁) 0)
  rw [add_sub_cancel_left] at g₃
  exact g₃.trans (add_le_add g₁ g₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
