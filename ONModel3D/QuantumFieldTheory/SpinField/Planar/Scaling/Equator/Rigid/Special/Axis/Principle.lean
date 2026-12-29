module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vector

/-! A bounded analytic comparison reaching its global maximum on the
axis is constant. The angle and the boundary cutoff are chosen before
the past tip is sent to infinity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter Set Strip MeasureTheory Projection.Axis
open scoped Real Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem principle {Z : ℝ → ℝ} (hc : Continuous Z) (hm : ∀ v, Z v ≤ Z 0)
    (hw : ∀ ε > (0:ℝ), ∃ (A : ℝ → ℝ → ClosedSubmodule ℝ E) (ξ : ℝ → E) (e Y : ℝ),
      UpperTest (deviation (Strip.reading A ξ) e 1 Y) ∧ Common A ξ e 1 Y ∧
      ∀ c ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, ∀ δ > (0:ℝ), ∀ᶠ a in atTop,
        ∃ (X : ℂ → E) (V : E) (b : ℝ), X 0 = ξ a ∧ Endpoint (A a (tip Y a c)) (X 0) ∧
          Half.Bounded X ∧ (∀ t : ℝ, X t ∈ A a (tip Y a c)) ∧
          HasDerivAt (fun t : ℝ => X t) V 0 ∧
          leading e Y a c - ε ≤ (⟪X 0,V⟫_ℂ).im ∧ |b| ≤ ε ∧
          (∀ t : ℝ, ‖X t‖ ^ 2 ≤ ‖X 0‖ ^ 2 + b * base t + ε * base t ^ 2) ∧
          (∀ t : ℝ, ‖X (t + π * Complex.I)‖ ^ 2 ≤ K) ∧
          (∀ t : ℝ, δ ≤ |ratio t-c| → ‖X (t + π * Complex.I)‖ ^ 2 - ‖X 0‖ ^ 2 ≤
            Z (top c (ratio t)) - Z 0 + 2*ε)) :
    ∀ v, Z v = Z 0 := by
  intro v
  by_contra hv
  obtain ⟨G,H,hG,hi,hH,h₀,h₁,hH',hdrop⟩ := drop hc hm ((hm v).lt_of_ne hv)
  let I := ∫ r in Ioo (0:ℝ) 1, H r
  have hp : 0 < (∫ c, G c ∂angle) * I / (2*π) :=
    div_pos (mul_pos hi hH') (by positivity)
  have ht : Tendsto price (𝓝[>] 0) (𝓝 0) := by
    have hu : Continuous price := by unfold price; fun_prop
    simpa only [show price 0 = 0 by simp [price]] using
      (hu.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hprice⟩ := (he.and (ht.eventually_lt_const hp)).exists
  obtain ⟨A,ξ,e,Y,hu,hb,h⟩ := hw ε hε
  let f : ℝ → ℝ := fun c => G c * I / (2*π) - price ε
  have hg := (hG.mul_const I).div_const (2*π)
  have hf : Integrable f angle := hg.sub (integrable_const _)
  have hl (c : ℝ) (hcc : c ∈ Ioo (0:ℝ) 1) :
      Below (deviation (Strip.reading A ξ) e 1 Y) c (f c) := by
    obtain ⟨K,hK⟩ := h c hcc
    obtain ⟨δ,hδ,hd⟩ := vector (E := E) (K := K) hcc hH h₀ h₁ (hdrop c) hε
    intro b hb'
    filter_upwards [hK _ hδ] with a ha
    obtain ⟨X,V,w,hx,hA,hB,hxA,hd',hL,hb'',hl,ht',hu'⟩ := ha
    have hle := hd _ X V _ w hA hB hxA hd' hL hb'' hl ht' hu'
    rw [hx] at hle
    change b < (form (A a (tip Y a c)) (ξ a) - leading e Y a c) / 1
    rw [div_one]
    exact hb'.trans_le hle
  have hle : (∫ c, f c ∂angle) ≤ 0 := hu.compare fun z hz =>
    ((hb.floor one_pos).integral hu hf hl hz).frequently.mono fun _ h' => h'.le
  unfold f at hle
  rw [integral_sub hg (integrable_const _),integral_div,integral_mul_const,
    integral_const,probReal_univ,one_smul] at hle
  exact hprice.not_ge (sub_nonpos.mp hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
