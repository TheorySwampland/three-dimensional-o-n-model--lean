module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Square
import Mathlib.Tactic.Linarith

/-! The reflected distance may vary along a subsequence of the
given row. Compactness selects its limiting ratio and the high-energy
estimate gives the same constant throughout the closed interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical
open Stress.Fixed.Gap.Screen.Mode

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}
variable {A C ε δ ρ t : ℝ} {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {m k r d : ℕ} {f g : ℕ → Site → Site} {w v : ℕ → Site → ℝ}
    {U V : Point 2 → Point 2} {α β : Point 2 → ℝ}
    {τ : ℕ → ℕ} {T : Hilbert K Δ →L[ℝ] Hilbert K Δ}

variable {b : ℕ → ℕ} [FiniteDimensional ℝ (low K Δ)]

private theorem moving_decay (h : Row ν z K Δ n)
    {H : ℝ} (hH : 128 ≤ H)
    (hb : Tendsto (fun j => (b j:ℝ) / n j) atTop (𝓝 H))
    (d : ℕ) (hC : 0 < C) (hρ : 0 < ρ)
    (he : 0 < ε) (he' : ε ≤ (64/H)^24) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ P : Poly (n j), P.Bound ν d C → second ν P.eval ≤ B →
      project K Δ (input K Δ z ρ P) = 0 →
      ‖input K Δ z ρ P‖^2 ≤ B + 1 →
      second ν (P.eval - observe ρ P) ≤ ε^2 →
      (b j:ℝ)^12 * Shell.mirror ν P.eval (b j) ≤ bound B * (n j:ℝ)^12 := by
  have hn := h.grows
  have hc := h.conformal
  have ho := h.bounded
  have hf := outer_model (magnetic_conformal hc) hH
  have hg := inner_model (magnetic_conformal hc)
  obtain ⟨δ₁,hδ₁,h₁⟩ := h.square hf d hC one_pos
  obtain ⟨δ₂,hδ₂,h₂⟩ := h.observe_small d hC he
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hcmp := h.agreement (reflected_rule hc ho hH) hf hg (tracks_reflect hn hb)
    (tracks_id n) hδ hρ
  filter_upwards [hn.eventually (eventually_gt_atTop 0), h₁ δ hδ (min_le_left ..),
    h₂, h.tables hcmp d hC he,
    hb.eventually_le_const (by linarith : H < 2*H)]
    with j hr hsize htr hpair ht P hp h₂' hv hsize' he₁
  have hu : ‖output K Δ z H δ P‖^2 ≤ B + 1 :=
    (hsize P hp).trans (add_le_add h₂' le_rfl)
  exact rate_of_mirror hH hr ht (mirror_of_agreement h.free hc ho hH h₂' he he' hv hsize' hu
    he₁ (htr δ hδ (min_le_right ..) P hp) (hpair P P hp hp))

theorem Row.decay (h : Row ν z K Δ n)
    (d : ℕ) (hC : 0 < C) (B : ℝ) {N : ℕ} (hN : 128 ≤ N) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ j : ℕ in atTop,
      ∀ P : Poly (n j), P.Bound ν d C → second ν P.eval ≤ B →
      project K Δ (input K Δ z ρ P) = 0 →
      ∀ a : ℕ, 128*n j ≤ a → a ≤ N*n j →
      (a:ℝ)^12 * Shell.mirror ν P.eval a ≤ bound B * (n j:ℝ)^12 := by
  have hi := inner_model (magnetic_conformal h.conformal)
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  let e : ℝ := (64 / (N:ℝ))^24
  have he : 0 < e := pow_pos (by positivity) _
  obtain ⟨ρ₁,hρ₁,h₁⟩ := h.square hi d hC one_pos
  obtain ⟨ρ₂,hρ₂,h₂⟩ := h.observe_small d hC he
  refine ⟨min ρ₁ ρ₂,lt_min hρ₁ hρ₂,?_⟩
  intro ρ hρ hle
  by_contra! hfail
  have hrow (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ ∃ (P : Poly (n j)) (a : ℕ),
      P.Bound ν d C ∧ second ν P.eval ≤ B ∧ project K Δ (input K Δ z ρ P) = 0 ∧
      (a:ℝ)/n j ∈ Set.Icc 128 (N:ℝ) ∧
      bound B * (n j:ℝ)^12 < (a:ℝ)^12 * Shell.mirror ν P.eval a := by
    obtain ⟨j,⟨P,hp,hb,hv,a,ha,hna,hbad⟩,hr,hr'⟩ :=
      (hfail.and_eventually ((eventually_ge_atTop i).and (h.grows.eventually_gt_atTop 0))).exists
    have hpos : 0 < (n j:ℝ) := Nat.cast_pos.mpr hr'
    refine ⟨j,hr,P,a,hp,hb,hv,⟨(le_div_iff₀ hpos).mpr ?_,(div_le_iff₀ hpos).mpr ?_⟩,hbad⟩
    · exact_mod_cast ha
    · exact_mod_cast hna
  choose r hr P b hp hb hv ha he₀ using hrow
  obtain ⟨H,hH,τ,hτ,hl⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (b j:ℝ) / n (r j)) ha
  have hg : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  have ht := hg.comp hτ.tendsto_atTop
  have he' : e ≤ (64/H)^24 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      (by linarith only [hH.1]) hH.2) _
  have hd := moving_decay (h.subseq ht) hH.1 (b := b ∘ τ) hl d hC hρ he he' B
  obtain ⟨j,hj,hh₁,hh₂⟩ := (hd.and (ht.eventually
    ((h₁ ρ hρ (hle.trans (min_le_left ..))).and h₂))).exists
  exact (he₀ (τ j)).not_ge (hj (P (τ j)) (hp _) (hb _) (hv _)
    ((hh₁ _ (hp _)).trans (add_le_add (hb _) le_rfl))
    (hh₂ ρ hρ (hle.trans (min_le_right ..)) _ (hp _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
