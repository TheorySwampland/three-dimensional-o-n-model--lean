module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Eventual

/-! The limiting inequality for finitely many centres. Its last term is an error which is arbitrarily small once the mean deficit of the limit windows is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State State.Arrival Long.Cone.Flow
open Bridge.Prediction (Shrink)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η l J α ε ρ : ℝ} {v : ℕ → ℕ} {M B n : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {U : Space → ℝ}
  {ω κ ζ κ' κ'' φ : Space → ℝ} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

/-- The data of the limiting inequality. -/
structure Frame (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (U : Space → ℝ)
    (α l J ρ : ℝ) (ω κ ζ κ' κ'' : Space → ℝ) (T : Finset Site) (c : Site → Space) (g : Site → ℝ) :
    Prop where
  rate : 1/2 ≤ l
  size : 0 < J
  terminal : Window ω 1
  short : Window κ 1
  loops : Window ζ 1
  wide : Window κ' 8
  wider : Window κ'' 8
  centre : ∀ i ∈ T, ‖c i‖ ≤ 7
  weight : ∀ i ∈ T, 0 ≤ g i
  cover : ∀ x, ∑ i ∈ T, g i * shift (c i) ω x ≤ 1
  first : Covers ω κ κ'
  second : ∀ z, ω z ≠ 0 → ∀ y, κ' y ≤ κ'' (y+z)
  leg : (∫ x, κ' x * lift (green ν v) x) < J/α
  pair : 2 * joined U α [ω] κ'' κ'' < 2*J^2/α * ∫ x, ω x
  mass : 0 < ∫ x, ω x
  clock : 0 < ∫ x, ζ x
  thin : ∑ i ∈ T, g i * ((∫ x, shift (c i) ω x) - 2/(2*J^2/α) *
    (joined U α [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) -
      2*l*joined U α [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ))) < ρ

theorem pass (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hα : 0 < α) (hB : Shrink ν B) (hM : B*16 ≤ M)
    [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S U k) (hF : Free ν v 𝒰 U α) (hI : Inner ν v 𝒰 S U α) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {l J : ℝ} {ω κ ζ κ' κ'' : Space → ℝ} {T : Finset Site} {c : Site → Space}
      {g : Site → ℝ}, Frame ν v U α l J ρ ω κ ζ κ' κ'' T c g →
        ∑ i ∈ T, g i * lowerRead (target h₀ k U) l (shift (c i) ω) (shift (c i) ζ) ≤
          2/J * ∑ i ∈ T, g i * upperRead (target h₀ k U) l (shift (c i) ω) (shift (c i) κ)
            (shift (c i) ζ) + ε := by
  obtain ⟨ρ,hρ,hthin⟩ := thin h hη hB hM hε
  refine ⟨ρ,hρ,fun {l J ω κ ζ κ' κ'' T c g} hD => ?_⟩
  have hJ := hD.size
  have hm : 0 < 2*J^2/α := by positivity
  have hw {i : Site} (hi : i ∈ T) := shift_seven hD.terminal hD.centre hi
  have hk {i : Site} (hi : i ∈ T) := shift_seven hD.short hD.centre hi
  have hz {i : Site} (hi : i ∈ T) := shift_seven hD.loops hD.centre hi
  have hzp (i : Site) : 0 < ∫ x, shift (c i) ζ x := by
    refine hD.clock.trans_eq ?_
    exact (integral_sub_right_eq_self ζ (c i)).symm
  have hread {i : Site} (L : List (Space → ℝ)) (f : Space → ℝ) (hL : ∀ φ ∈ L, Window φ 8) (hf : Window f 8) :
      Tendsto (fun i => reading (S i) ν (v i) L f) 𝒰 (𝓝 (target h₀ k U L f)) := by
    cases L with
    | nil => exact hE.2 f hf
    | cons φ L => exact hC.2 (φ :: L) f (List.cons_ne_nil _ _) hL hf
  have hlow : Tendsto (fun j => ∑ i ∈ T, g i * lowerRead (reading (S j) ν (v j)) l (shift (c i) ω) (shift (c i) ζ))
      𝒰 (𝓝 (∑ i ∈ T, g i * lowerRead (target h₀ k U) l (shift (c i) ω) (shift (c i) ζ))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    have hr (L : List (Space → ℝ)) (hL : ∀ φ ∈ L, φ = shift (c i) ζ) :=
      hread (i := i) L (shift (c i) ω) (fun φ hφ => (hL φ hφ).symm ▸ hz hi) (hw hi)
    exact (((hr [] (by simp)).sub ((hr [_] (by simp)).const_mul _)).add ((hr [_,_] (by simp)).const_mul _)).sub
      ((hr [_,_,_] (by simp)).const_mul _)
  have hupp : Tendsto (fun j => ∑ i ∈ T, g i * upperRead (reading (S j) ν (v j)) l (shift (c i) ω)
      (shift (c i) κ) (shift (c i) ζ)) 𝒰 (𝓝 (∑ i ∈ T, g i * upperRead (target h₀ k U) l (shift (c i) ω)
        (shift (c i) κ) (shift (c i) ζ))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    have hr (L : List (Space → ℝ)) (hL : ∀ φ ∈ L, φ = shift (c i) ω ∨ φ = shift (c i) ζ) :=
      hread (i := i) L (shift (c i) κ) (fun φ hφ => by
        rcases hL φ hφ with rfl | rfl
        · exact hw hi
        · exact hz hi) (hk hi)
    exact (((hr [_] (by simp)).const_mul _).sub ((hr [_,_] (by simp)).const_mul _)).add
      ((hr [_,_,_] (by simp)).const_mul _)
  have hweight : Tendsto (fun j => ∑ i ∈ T, g i * ((∑ x : ↥(S j).box,
      shift (c i) ω (place (v j) (S j).o x.val)) / ((2:ℝ)^(v j))^3 - 2/(2*J^2/α) *
        (between (S j) ν (v j) [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) /
          (((2:ℝ)^(v j))^6 * axial ν (2^(v j))) -
          2*l*(between (S j) ν (v j) [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ) /
            (((2:ℝ)^(v j))^6 * axial ν (2^(v j))))))) 𝒰
      (𝓝 (∑ i ∈ T, g i * ((∫ x, shift (c i) ω x) - 2/(2*J^2/α) *
        (joined U α [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) -
          2*l*joined U α [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ))))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    refine ((state_volume h.grows hS hB hM (hw hi)).mono_left h𝒰).sub (Tendsto.const_mul _ ?_)
    refine (hI [shift (c i) ω] _ _ (List.cons_ne_nil _ _) (by simp) (by simpa using hw hi) (hk hi) (hk hi)).sub
      (Tendsto.const_mul _ ?_)
    exact hI [shift (c i) ω,shift (c i) ζ] _ _ (List.cons_ne_nil _ _) (by simp)
      (by simpa using ⟨hw hi,hz hi⟩) (hk hi) (hk hi)
  have hloop : ∀ᶠ j in 𝒰, ∀ i ∈ T, Local (S j) ν (v j) l (shift (c i) ζ) :=
    (T.eventually_all (l := atTop)).mpr (fun i hi =>
      local_eventually h hS hB hM hD.rate (hz hi) (hzp i)) |>.filter_mono h𝒰
  have hleg := (leg_cap h hη hD.wide (by norm_num) hD.leg).filter_mono h𝒰
  have hpair := pair_cap h h𝒰 hF (hD.terminal.widen (by norm_num)) hD.mass hD.wide.nonneg hD.wider hD.second hD.pair
  refine le_of_tendsto_of_tendsto hlow ((hupp.const_mul (2/J)).add_const ε) ?_
  filter_upwards [hloop,hleg,hpair,hweight.eventually_lt_const hD.thin,hthin.filter_mono h𝒰] with j h₁ h₂ h₃ h₄ h₅
  have hcap : Capped ν (v j) κ' (J/α) (2*J^2/α) := ⟨h.free,hD.wide,h₂,h₃⟩
  have hP : Placed (S j) ν (v j) l ζ T c := ⟨h₁⟩
  have hb := balance hcap (by positivity) hm hP hD.first hD.terminal.nonneg hD.short.nonneg hD.weight
    (hS j).intact.nonneg (hS j).intact.upper (hS j).row_pos
  have hmem := burden_mem hcap hm hP hD.first hD.terminal.nonneg hD.short.nonneg hD.weight
    (hS j).intact.nonneg (hS j).intact.upper hD.cover
  have hs := burden_sum hcap hm hP hD.terminal.nonneg hD.short.nonneg hD.weight
  have ht := h₅ (S j) (hS j) _ (fun x => (hmem x).1) (fun x => (hmem x).2)
    (burden_panel hD.terminal hD.centre) (hs.trans (mul_le_mul_of_nonneg_right h₄.le (by positivity)))
  have he : 4*(J/α)/(2*J^2/α) = 2/J := by field_simp; norm_num
  rw [he] at hb
  exact hb.trans (add_le_add_right ((div_le_iff₀ (hS j).row_pos).mpr ht) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
