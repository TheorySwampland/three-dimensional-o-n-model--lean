module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Marked

/-! The windowed word with one smeared mark, one leg of each sign and one fixed double of the opposite sign. The two legs may overlap, since their pair function is integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel)
open Harmonic.Limit (Joint)
open Harmonic.Spatial (point index point_dist Lift)
open Harmonic.Volume (major)
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η t M : ℝ} {L : ℕ} {a b ψ : Point 2 → ℝ} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
  {x : ι → Site} {X : Point 2}

theorem integrable_last (C R : ℝ) :
    IntegrableOn (fun Y : Fin 3 → Point 2 => major C (Y 1-Y 2)) (Metric.closedBall 0 R) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Point 2) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Point 2) 0
  have h₁ : Integrable ((Metric.closedBall (0 : Point 2) R).indicator fun _ => (1:ℝ)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have h₂ := (integrable_pair C R).integrable_indicator (measurableSet_closedBall (x := (0 : Fin 2 → Point 2)) (ε := R))
  have h₃ := (he.integrable_comp_emb e.measurableEmbedding).mpr (h₁.mul_prod h₂)
  refine h₃.integrableOn.congr_fun (fun Y hY => ?_) measurableSet_closedBall
  have hY' := mem_closedBall_zero_iff.mp hY
  have hR := (norm_nonneg Y).trans hY'
  change (Metric.closedBall (0 : Point 2) R).indicator (fun _ => (1:ℝ)) (Y 0) *
    (Metric.closedBall (0 : Fin 2 → Point 2) R).indicator (fun Z => major C (Z 0-Z 1)) (fun j => Y j.succ) = _
  have hm : (fun j : Fin 2 => Y j.succ) ∈ Metric.closedBall (0 : Fin 2 → Point 2) R :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR).mpr fun j => (norm_le_pi_norm Y j.succ).trans hY')
  rw [indicator_of_mem (mem_closedBall_zero_iff.mpr ((norm_le_pi_norm Y 0).trans hY')),
    indicator_of_mem hm,one_mul]
  rfl

/-- A smeared positive double, one smeared leg of each sign and a fixed negative double. -/
def mixedLabel : Fin 3 ⊕ Unit → Label := Sum.elim ![.doublePlus,.plus,.minus] fun _ => .doubleMinus

theorem mixed_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (y : Fin 3 → Site) (z : Unit → Site) :
    kernel ν R mixedLabel (Sum.elim y z) =
      mixed ν (y 0) (z ()) (y 1) (y 2) / (amplitude ν R^2 * axial ν R) := by
  have h₁ : Harmonic.value ν mixedLabel (Sum.elim y z) = mixed ν (y 0) (z ()) (y 1) (y 2) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fin.prod_univ_three,Fintype.prod_unique,mixed]
    change Dipole.corr ν (StatisticalMechanics.PhaseDiagram.XY.evaluation (y 0)^2 *
      StatisticalMechanics.PhaseDiagram.XY.evaluation (y 1) *
      (StatisticalMechanics.PhaseDiagram.XY.evaluation (y 2))⁻¹ *
      (StatisticalMechanics.PhaseDiagram.XY.evaluation (z ())^2)⁻¹) = _
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have h₂ : Harmonic.norm ν R mixedLabel = amplitude ν R^2 * axial ν R := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fin.prod_univ_three,Fintype.prod_unique]
    change amplitude ν R*Real.sqrt (axial ν R)*Real.sqrt (axial ν R)*amplitude ν R = _
    rw [mul_assoc (amplitude ν R),Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
    ring
  rw [kernel,h₁,h₂]

/-- The word with two marks on one chain converges, also when the two leg windows overlap. -/
theorem mixed_limit_on {P : ℕ → Prop} [f.NeBot] (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hc : ∀ k, Continuous (![ψ,a,b] k))
    (hp : ∀ k, Bump (![ψ,a,b] k) M L) (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X))
    (hψ : ∀ Y, ψ Y ≠ 0 → t ≤ dist Y X) (ha : ∀ Y, a Y ≠ 0 → t ≤ dist Y X)
    (hb : ∀ Y Z, b Y ≠ 0 → ψ Z ≠ 0 → t ≤ dist Y Z) :
    let p := ![ψ,a,b]
    Integrable (fun Y => weighted ν f v p mixedLabel (Sum.elim Y fun _ => X)) ∧
    Tendsto (fun i => smear ν (v i) p mixedLabel fun _ => x i) f
      (𝓝 (∫ Y, weighted ν f v p mixedLabel (Sum.elim Y fun _ => X))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ z : Unit → ↥Λ, (∀ j, (z j).val = x i) →
      |reading Λ ν (v i) p mixedLabel z / Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr) -
        ∫ Y, weighted ν f v p mixedLabel (Sum.elim Y fun _ => X)| ≤ ε := by
  intro p
  have hν := h.free
  obtain ⟨L',hL⟩ := scene hx ht L
  obtain ⟨c,K,hc₀,hK,hu⟩ := unitary_on h hw hv hη hη' (half_pos ht) L'
  obtain ⟨C,hC,hpair⟩ := pair_bound hν hη.le
  let D := (K^2+K^3)/c
  have hD : 0 < D := by positivity
  have hB : IntegrableOn (fun Y : Fin 3 → Point 2 => D*(1+major (9*C) (Y 1-Y 2))) (Metric.closedBall 0 ((L:ℝ)+1)) :=
    ((integrableOn_const (measure_closedBall_lt_top.ne)).add (integrable_last _ _)).const_mul D
  obtain ⟨h₁,h₂⟩ := smear_limit h (Nat.cast_nonneg L) hc (fun k => (hp k).support) mixedLabel
    (z := fun i _ => x i) (Z := fun _ => X) (fun _ => hx) (fun _ _ _ => rfl) hB (fun Y => by
      change 0 ≤ D*(1+major (9*C) (Y 1-Y 2))
      unfold major
      positivity) (by
      filter_upwards [hL,hu,h.grows.eventually hpair,h.selected] with i ⟨hx₀,hin,hfar⟩ hU hq hsel Y _ hY hy
      have hr : (0:ℝ) < 2^(v i) := by positivity
      have hA := Threshold.axial_pos hν (2^(v i))
      have hG : 0 < amplitude ν (2^(v i))^2*axial ν (2^(v i)) := mul_pos (pow_pos (amplitude_pos hν _) 2) hA
      rw [mixed_kernel hν,div_le_iff₀ hG]
      let y := cells (v i) Y
      have hbox (k : Fin 3) : y k ∈ box (L'*2^(v i)) := hin _ ((hp k).lattice (hy k))
      have hbψ : t/2*(2:ℝ)^(v i) ≤ dist (y 2) (y 0) := by
        have h₁ := hb _ _ (hy 2) (hy 0)
        rw [point_dist,le_div_iff₀ hr] at h₁
        exact (mul_le_mul_of_nonneg_right (half_le_self ht.le) hr.le).trans h₁
      have hm := hU.mixed_le hν hc₀ hK (hbox 0) hx₀ (hbox 1) (hbox 2) (hfar _ (hψ _ (hy 0))) hbψ (hfar _ (ha _ (hy 1)))
      have hne : Y 1 ≠ Y 2 := fun he => by
        have := (Sum.elim_injective.mp hY).1 he
        exact absurd this (by decide)
      have hc := pair_cells hC (hq hsel) hne
      rw [div_le_iff₀ hA] at hc
      refine hm.trans ?_
      have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg hD.le (sq_nonneg (amplitude ν (2^(v i)))))
      change D*(amplitude ν (2^(v i))^2*(axial ν (2^(v i))+twoPoint ν (index (v i) (Y 1)-index (v i) (Y 2)))) ≤ _
      linarith only [h₃])
  refine ⟨h₁,h₂,fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp h₂ (ε/2) (half_pos he)] with i hi
  filter_upwards [reading_limit (n := v i) hν hp (q := mixedLabel) (fun _ => x i) (half_pos he)] with Λ hΛ z hz
  have h₃ := hΛ z hz
  rw [Real.dist_eq] at hi
  exact (abs_sub_le _ (smear ν (v i) p mixedLabel fun _ => x i) _).trans (by linarith only [h₃,hi])

theorem mixed_limit [f.NeBot] (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hc : ∀ k, Continuous (![ψ,a,b] k))
    (hp : ∀ k, Bump (![ψ,a,b] k) M L) (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X))
    (hψ : ∀ Y, ψ Y ≠ 0 → t ≤ dist Y X) (ha : ∀ Y, a Y ≠ 0 → t ≤ dist Y X)
    (hb : ∀ Y Z, b Y ≠ 0 → ψ Z ≠ 0 → t ≤ dist Y Z) :
    let p := ![ψ,a,b]
    Integrable (fun Y => weighted ν f v p mixedLabel (Sum.elim Y fun _ => X)) ∧
    Tendsto (fun i => smear ν (v i) p mixedLabel fun _ => x i) f
      (𝓝 (∫ Y, weighted ν f v p mixedLabel (Sum.elim Y fun _ => X))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ z : Unit → ↥Λ, (∀ j, (z j).val = x i) →
      |reading Λ ν (v i) p mixedLabel z / Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr) -
        ∫ Y, weighted ν f v p mixedLabel (Sum.elim Y fun _ => X)| ≤ ε :=
  mixed_limit_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hc hp hx hψ ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
