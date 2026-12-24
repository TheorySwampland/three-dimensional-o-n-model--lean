module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.FreeLoss

/-! The calm of the marked time between two local windows along states with full radii. The estimate for chosen sets needs only bounded units at the scale used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (points)
open Relative.Probe (frame)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {κ f : Space → ℝ} {ρ p A : ℝ}
  {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

private theorem share {a b : ℝ≥0∞} (hb : b ≠ ⊤) : a/(b+1)*b ≤ a :=
  (mul_le_mul' le_rfl le_self_add).trans (ENNReal.div_mul_cancel (by simp) (by simp [hb])).le

/-- The estimate for chosen sets along states at scales with bounded units. -/
theorem chosen_fit (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hA : 0 ≤ A) (hq : ∀ i, 0 ≤ (S i).q) (hv : Tendsto v 𝒰 atTop) (hfit : ∀ᶠ i in 𝒰, Fit ν p A M (S i) (v i))
    {σ : ∀ i, (media hν v S hq i).I → ℝ≥0∞} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hσ : ∀ᶠ i in 𝒰, inflow (S i) (v i) (σ i) ≤ D) (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S hq) ρ σ fun i => (media hν v S hq i).raw f := by
  intro l φ hl hφ ε hε
  obtain ⟨B,hB,hb⟩ := Window.bounded hf
  let ε₀ := min ε 1
  have hε₀ : ε₀ ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hε) one_pos).ne'
  have hε₁ : ε₀/2 ≠ 0 := (ENNReal.half_pos hε₀).ne'
  have hε₂ : ε₀/2 ≠ ⊤ := (ENNReal.div_lt_top (min_lt_of_right_lt ENNReal.one_lt_top).ne two_ne_zero).ne
  let e := ε₀/2/(D+1)
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε₁,by simp [hD]⟩
  have he' : e ≠ ⊤ := (ENNReal.div_lt_top hε₂ (by simp)).ne
  obtain ⟨C,v₀,hC,hc⟩ := settle (p := p) (A := A) (B₀ := B) hν hp hp' hM hρ hA hl hφ hB.le
    (ENNReal.toReal_pos he he')
  let δ := ε₀/2/(ENNReal.ofReal C+1)
  refine ⟨δ,ENNReal.div_ne_zero.mpr ⟨hε₁,by simp⟩,?_⟩
  filter_upwards [hfit,hv.eventually (eventually_ge_atTop v₀),hσ] with i h₁ h₃ h₄ B' hB' hball hm
  have h := hc (S i) (v i) h₁ h₃ (σ i) ((media hν v S hq i).raw f)
    (raw_panel hρ hf hb) B' hB' fun r y hy => mem_ball.mpr (hball r y hy)
  refine h.trans ?_
  rw [ENNReal.ofReal_toReal he']
  calc _ ≤ e*D + ENNReal.ofReal C*δ := add_le_add (mul_le_mul' le_rfl h₄) (mul_le_mul' le_rfl hm)
    _ ≤ ε₀/2 + ε₀/2 := by
      refine add_le_add (share hD) ?_
      rw [mul_comm]
      exact share ENNReal.ofReal_ne_top
    _ = ε₀ := ENNReal.add_halves _
    _ ≤ ε := min_le_left _ _

/-- The calm between two local windows for full radii and a vanishing shortage of the panel. -/
theorem calm_full (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hA : 0 ≤ A) (hq : ∀ i, 0 ≤ (S i).q) (h1 : ∀ i, (S i).q = 1) (hv : Tendsto v 𝒰 atTop)
    (hfit : ∀ᶠ i in 𝒰, Fit ν p A M (S i) (v i))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, ∀ D : Finset ↥(S i).box, points D = frame (S i).o (v i) →
      Chain.Projection.shortage (S i).graph (flat D) 1 ≤ ε * Margin.bulk ν (v i) ^ 2)
    (hκ : Window κ ρ) (hf : Window f ρ) :
    Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).spot κ) fun i => (media hν v S hq i).raw f := by
  have hbd {l : List (Space → ℝ)} (hl : Windows l ρ) := spot_bounded (p := p) hν hp hp' hM hρ hA hl hκ A
  refine Chosen.calm ?_ ⟨fun l hl => ?_,⟨32^3,hfit.mono fun i hi => state_count hν hM hρ hi.ready⟩,fun a b ha hb => ?_,
    fun a b ha hb => ?_⟩
  · obtain ⟨K,hK,hk⟩ := hbd Windows.nil
    refine chosen_fit hν hp hp' hM hρ hA hq hv hfit hK (hfit.mono fun i hi => ?_) hf
    obtain ⟨u₁,u₂⟩ := record_units hi.record
    exact (inflow_load (S i) (v i) _).trans_le (hk (S i) (v i) hi.ready hi.pristine u₁ u₂)
  · obtain ⟨K,hK,hk⟩ := hbd hl
    obtain ⟨B,_,hb⟩ := Window.bounded hf
    refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,hfit.mono fun i hi => ?_⟩
    obtain ⟨u₁,u₂⟩ := record_units hi.record
    exact (load_scale (S i).graph (hq i) (raw_panel hρ hf hb)).trans
      (mul_le_mul_right (hk (S i) (v i) hi.ready hi.pristine u₁ u₂) _)
  · obtain ⟨K,hK⟩ := state_upper (M := M) hν hp hp' hρ hA ha hb A
    refine ⟨K,hfit.mono fun i hi => ?_⟩
    obtain ⟨u₁,u₂⟩ := record_units hi.record
    exact hK (S i) (v i) hi.ready u₁ u₂
  · obtain ⟨K,hK,hk⟩ := local_loss (M := M) hν hp hp' hM hρ hA hκ hf ha hb
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let θ := min 1 (ε/(K+1))
    have hθ : θ ≠ ⊤ := (min_lt_of_left_lt ENNReal.one_lt_top).ne
    have hθ₀ : 0 < θ.toReal := ENNReal.toReal_pos (lt_min one_pos (ENNReal.div_pos hε.ne' (by simp [hK]))).ne' hθ
    obtain ⟨e,he,hl⟩ := full_loss (M := M) hν hp hp' hM hθ₀
    filter_upwards [hfit,hs e he] with i hi hsi
    refine (hk (S i) (v i) hi.ready hi.pristine hi.record _ hθ₀.le
      (hl (S i) (v i) hi.ready (h1 i) hi.pristine hsi)).trans ?_
    rw [ENNReal.ofReal_toReal hθ,mul_comm]
    exact (mul_le_mul_left (min_le_right _ _) _).trans (share hK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
