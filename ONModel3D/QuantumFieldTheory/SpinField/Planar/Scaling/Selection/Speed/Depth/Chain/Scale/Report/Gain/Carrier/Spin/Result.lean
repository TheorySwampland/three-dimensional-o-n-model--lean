module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Letter layers of one input along a chain of true reports. The low part
is removed at every level; the removed coefficients and all layers decay
geometrically, in every moment, with constants free of the chain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Meet
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

theorem spread_norm {ν : ProbabilityMeasure Ω}
    (hT : ∀ e, MeasurePreserving (θ e) ν.toMeasure ν.toMeasure) {D : Finset Site} (hD : D.Nonempty)
    {X : Ω → ℝ} (hX : IsBoundedObservable X) {w : ℕ} (hw : 1 ≤ w) :
    lpNorm (spread D X) w ν.toMeasure ≤ lpNorm X w ν.toMeasure := by
  have hc : (0:ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have h₁ : lpNorm (spread D X) w ν.toMeasure =
      (D.card:ℝ)⁻¹*lpNorm (∑ v ∈ D, fun σ => X (θ v σ)) w ν.toMeasure := by
    have h := lpNorm_const_smul (D.card:ℝ)⁻¹ (∑ v ∈ D, fun σ => X (θ v σ)) ν.toMeasure (p := w)
    rw [coe_nnNorm,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at h
    rw [← h]
    refine congrArg (fun Y : Ω → ℝ => lpNorm Y w ν.toMeasure) (funext fun σ => ?_)
    rw [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rfl
  have h₂ (v : Site) : lpNorm (fun σ => X (θ v σ)) w ν.toMeasure = lpNorm X w ν.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hX.1.aestronglyMeasurable (hT v))
  rw [h₁,inv_mul_le_iff₀ hc]
  refine (lpNorm_sum_le (fun v _ => bounded_memLp (shift_bounded hX v) ν w)
    (by exact_mod_cast hw)).trans ?_
  simp only [h₂,sum_const,nsmul_eq_mul]
  exact le_rfl

theorem letter_decay_uniform {E : Type*} [NormedAddCommGroup E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ > (0:ℝ), ∀ {q : ℕ}, 0 < q → ∀ m : ℕ, ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ),
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Nonempty A] {K : Channel (width m) A} {c : Law A}
      {ℓ t u v s : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor A 0 (ℓ i)} {η δ' : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒳 : Set (Ω → ℝ)}
      {𝒱 : ℕ → Set (Ω → A → ℝ)} {n : ℕ} {X : Ω → ℝ} {V : Ω → A → ℝ} {M : ℝ} {p : ℕ → Letters A}
      (hr : ∀ i, Reported ν (p i) (P i) κ δ') (hh : ∀ i, Homogeneous (p i))
      (hk : ∀ i < n, K.push (p i) = p (i+1)) {Λ : ∀ i, E → Hilbert (p i)}
      (W : ∀ i, Hilbert (p i)), δ' ≤ δ →
      Course ν K c q ℓ t u v s (fun i => reader (P i)) C η low coef 𝒳 𝒱 n → t 0*m ≤ ℓ 0 →
      2*((width m:ℝ)^3*H*η) ≤ 1 → X ∈ 𝒳 → IsBoundedObservable X →
      DependsOn X (box (u 0) : Set Site) → V ∈ 𝒱 0 → 0 < M → (∀ σ, |X σ| ≤ M) →
      (∀ σ, total V σ ≤ M) →
      (∀ i < n, ∀ x, Reads (reader (P i)) ν (Λ i x) (spread (grid (t i) m) (low i x)) fun _ _ => 0) →
      Reads (reader (P 0)) ν (W 0) (spread (grid (t 0) m) X) V →
      (∀ i (hi : i < n), W (i+1) = Carrier.advance (hh i) (hr i).entries_pos (hk i hi)
        (W i-Λ i (coef i (evolve K c ℓ t u (fun i => reader (P i)) low coef X V i).1))) →
      ∀ l ≤ n, Decays (p l) (2*k) d (D*M*ρ^l) (canon (hr l).entries_pos (W l)) ∧
        (l < n → ‖coef l (evolve K c ℓ t u (fun i => reader (P i)) low coef X V l).1‖ ≤
          C*M*(1/2)^l) := by
  obtain ⟨δ,hδ,hlayer⟩ := letter_layers hν
  refine ⟨δ,hδ,fun {q} hq m {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d,hd,C₁,hC₁,hlayer⟩ := hlayer k hk κ hκ
  obtain ⟨D,hD,ρ,hρ,hstate⟩ := state_decay (E := E) hH hp hq m (4*k-1) hC
  have h4k : 4*k-1+1 = 4*k := by omega
  refine ⟨d,hd,C₁*(max H 1*D),by positivity,ρ,hρ,?_⟩
  intro A _ _ _ _ K c ℓ t u v s P η δ' low coef 𝒳 𝒱 n X V M p hr hh hK Λ W hδ' h ht₀ hη hX hb hs hV
    hM hXM hVM hΛ h₀ hW l hl
  have hT (e : Site) : MeasurePreserving (θ e) ν.toMeasure ν.toMeasure :=
    (NonGaussian.Threshold.state_of_free hν).stationary e
  obtain ⟨hs₁,hs₂,hs₃⟩ := hstate h hη hX hb hs hV hM hXM hVM l hl
  obtain ⟨_,hG,hGs,hVl⟩ := h.member hX hb hs hV l hl
  have hreads := h.reads hh (fun i => (hr i).entries_pos) hK (StatisticalMechanics.free_isGibbs hν) hT
    hΛ hX hb hs hV W h₀ hW l hl
  have hch := h.change l hl
  have hVb := hch.bounded _ hVl
  have hu := h.steps.positive l
  have hgrid : (grid (t l) m).Nonempty := ⟨t l • 0,mem_image_of_mem _ (by
    exact WallGate.origin_mem m)⟩
  have hfit : t l*m ≤ ℓ l := by
    cases l with
    | zero => exact ht₀
    | succ l =>
      rw [h.cells.grid,h.cells.next]
      unfold Recovery.Layer.Band.Tree.combine
      rw [Nat.mul_comm]
      exact Nat.le_add_right _ _
  have hsupport : DependsOn (spread (grid (t l) m) (evolve K c ℓ t u (fun i => reader (P i)) low coef
      X V l).1) (box (3*ℓ l+1) : Set Site) := by
    intro σ τ e
    refine congrArg ((_:ℝ)⁻¹*·) (sum_congr rfl fun w hw => ?_)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine shift_dependsOn hGs (t l • x) fun y hy => e y (grid_cube hx ?_ hy)
    have := h.cells.wall l
    omega
  have hρl : 0 < ρ^l := pow_pos hρ.1 l
  refine ⟨(hlayer (hr l) hδ' hreads ⟨spread_bounded _ hG,hVb⟩ hsupport (hch.support _ hVl)
    (a := max H 1*(D*M*ρ^l)) (by positivity) ?_ ?_).mono le_rfl le_rfl (by
      refine le_of_eq ?_
      ring),hs₃⟩
  · refine (spread_norm hT hgrid hG (by omega)).trans ?_
    have h₁ := law_size hH hp hν hu hG hGs (4*k-1)
    rw [h4k] at h₁ hs₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hs₁ (zero_le_one.trans (le_max_right _ _)))
  · have hreach : ℓ l ≤ reach (ℓ l) := by unfold reach width; omega
    have h₁ := law_size hH hp hν (r := reach (ℓ l)) (by unfold reach; have := width_pos (ℓ l); omega)
      (total_bounded hVb) (total_support fun a => (hch.support _ hVl a).mono
        (Finset.coe_subset.mpr (Cut.box_subset hreach))) (4*k-1)
    rw [h4k] at h₁ hs₂
    exact h₁.trans (mul_le_mul_of_nonneg_left hs₂ (zero_le_one.trans (le_max_right _ _)))

theorem letter_decay {E : Type*} [NormedAddCommGroup E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) {q : ℕ} (hq : 0 < q)
    (m : ℕ) {C : ℝ} (hC : 0 < C) : ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ),
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Nonempty A] {K : Channel (width m) A} {c : Law A}
      {ℓ t u v s : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor A 0 (ℓ i)} {η δ' : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒳 : Set (Ω → ℝ)}
      {𝒱 : ℕ → Set (Ω → A → ℝ)} {n : ℕ} {X : Ω → ℝ} {V : Ω → A → ℝ} {M : ℝ} {p : ℕ → Letters A}
      (hr : ∀ i, Reported ν (p i) (P i) κ δ') (hh : ∀ i, Homogeneous (p i))
      (hk : ∀ i < n, K.push (p i) = p (i+1)) {Λ : ∀ i, E → Hilbert (p i)}
      (W : ∀ i, Hilbert (p i)), δ' ≤ δ →
      Course ν K c q ℓ t u v s (fun i => reader (P i)) C η low coef 𝒳 𝒱 n → t 0*m ≤ ℓ 0 →
      2*((width m:ℝ)^3*H*η) ≤ 1 → X ∈ 𝒳 → IsBoundedObservable X →
      DependsOn X (box (u 0) : Set Site) → V ∈ 𝒱 0 → 0 < M → (∀ σ, |X σ| ≤ M) →
      (∀ σ, total V σ ≤ M) →
      (∀ i < n, ∀ x, Reads (reader (P i)) ν (Λ i x) (spread (grid (t i) m) (low i x)) fun _ _ => 0) →
      Reads (reader (P 0)) ν (W 0) (spread (grid (t 0) m) X) V →
      (∀ i (hi : i < n), W (i+1) = Carrier.advance (hh i) (hr i).entries_pos (hk i hi)
        (W i-Λ i (coef i (evolve K c ℓ t u (fun i => reader (P i)) low coef X V i).1))) →
      ∀ l ≤ n, Decays (p l) (2*k) d (D*M*ρ^l) (canon (hr l).entries_pos (W l)) ∧
        (l < n → ‖coef l (evolve K c ℓ t u (fun i => reader (P i)) low coef X V l).1‖ ≤
          C*M*(1/2)^l) := by
  obtain ⟨δ,hδ,h⟩ := letter_decay_uniform (E := E) hν hH hp
  exact ⟨δ,hδ,h hq m hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
