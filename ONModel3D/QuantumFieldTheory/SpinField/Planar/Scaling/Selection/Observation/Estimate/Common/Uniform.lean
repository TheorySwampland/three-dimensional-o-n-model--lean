module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Uniform

/-! One scalar coefficient works with every admissible velocity,
independently of the number, labels, and positions of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian MeasureTheory Stress.Fixed Cover
open Speed (spacing)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C κ : ℝ}

def mass (ν : Law) {n : ℕ} (D : ℝ) (J θ : ℕ) (l : Fin n → Fin 2)
    (x : Fin n → Site) : ℝ :=
  spinMoment ν l x + (D * magnet ν θ)^n + (D * magnet ν (J*θ))^n

def allowance (ν : Law) {n : ℕ} (a : Spacing) (J H : ℕ) (D K N : ℝ)
    (l : Fin n → Fin 2) (x : Fin n → Site) : ℝ :=
  K*N*mass ν D J (stepRadius H J) l x * ((a.val * stepRadius H J)⁻¹)^(1/2:ℝ)

def Uniform (ν : Law) (J : ℕ) (A D η : ℝ) : Prop :=
  ∀ {t s h : ℝ} {m : ℕ} {d : ℤ} {z : Site} {X : Observable},
    let a := spacing t
    let M := horizon a s
    let r := reach t d
    Sizes a s h m → 16*J ≤ m → z ∈ offsets a m M d →
    IsScalarProbe X → DependsOn X (box r : Set Site) → (∫ σ, X σ ∂ν.toMeasure) = 0 →
    ∃ b : ℝ, ∀ {n k H : ℕ} {K N : ℝ} {l : Fin n → Fin 2} {x : Fin n → Site}
      {v : Flow n} (hn : 0 < n) (j : Fin n),
      d = (unpack k).1 → Layout m H M x → a.val * H ≤ 1 → Plateau a H x (v x) →
      1 ≤ K → (∀ i, a.val * ‖x i‖ ≤ K/4) →
      1 ≤ N → |mask a m M hn v x j k z| ≤ N →
      |mask a m M hn v x j k z * moment ν l x X (x j + z) -
        gain a m s d (unpack k).2 z * b * spinMoment ν l x| ≤
          A * allowance ν a J H D K N l x * (prediction X r * Real.exp (-η * |(d:ℝ)|))

theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hκ : 0 < κ) (hsingle : Single.Bound ν C κ) :
    ∃ (J : ℕ) (A D η : ℝ), 4096 ≤ J ∧ 0 < A ∧ 0 < D ∧ 0 < η ∧ Uniform ν J A D η := by
  obtain ⟨B₁,D₁,hB₁,hD₁,h₁⟩ := near hν hC hsingle
  obtain ⟨B₂,D₂,hB₂,hD₂,h₂⟩ := middle hν
  obtain ⟨ε,B₃,D₃,hε,hB₃,hD₃,h₃⟩ := Even.uniform hν
  let B := B₁ + B₂ + B₃
  let D := D₁ + D₂ + D₃
  let J := max 4096 ⌈B₁⌉₊
  let η := min κ (1/2)
  have hB : 0 < B := by unfold B; linarith
  have hD : 0 < D := by unfold D; linarith
  have hj : 4096 ≤ J := le_max_left ..
  have hη : 0 < η := lt_min hκ (by norm_num)
  have he : η ≤ 1/2 := min_le_right ..
  refine ⟨J,10000*B,D,η,hj,by positivity,hD,hη,?_⟩
  intro t s h m d z X a M r u hm hz hX hS h₀
  obtain ⟨hr,_,_,hsep,hbox⟩ := reach_bounds (by omega : 4096 ≤ m) hz
  obtain ⟨b,hb,hnear⟩ := h₁ (by omega : 1 ≤ r) hbox hsep hX hS
  refine ⟨b,?_⟩
  intro n k H K N l x v hn j hk p hu hv hK hx hN hμ
  let θ := stepRadius H J
  obtain ⟨hθ,_,_,hceil,hs,hd⟩ := p.witness hj (p.large_step hj hm).2 hu hK
  have ha : 0 < a.val := a.property
  have hθ' : 0 < θ := by dsimp [θ]; omega
  have hθH : θ ≤ H := (Nat.le_mul_of_pos_left θ (by omega : 0 < 16*J)).trans (step_upper H J)
  have hs' : a.val * θ ≤ 1 := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hθH) ha.le).trans hu
  have ha' : a.val ≤ 1 := (le_mul_of_one_le_right ha.le
    (show (1:ℝ) ≤ θ by exact_mod_cast hθ')).trans hs'
  have hp := prediction_nonneg X r
  have hm₁ := magnet_pos hν hθ'
  have hm₂ := magnet_pos hν (Nat.mul_pos (by omega : 0 < J) hθ')
  have hs₀ := (NonGaussian.Mesh.input_of_free hν).positive n l x
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (show B₁ ≤ B by unfold B; linarith) hp)
  have hg : |gain a m s d (unpack k).2 z| ≤ 1 := gain_le hz
  let R := ((a.val * θ)⁻¹)^(1/2:ℝ) * Real.exp (-η * |(d:ℝ)|)
  have hR : 0 ≤ R := by unfold R; positivity
  refine (comparison (Y := moment ν l x X (x j + z)) hB.le hN hK hp hR hs₀
    (show 0 ≤ (D * magnet ν θ)^n by positivity)
    (show 0 ≤ (D * magnet ν (J*θ))^n by positivity) hμ hg hb' ?_).trans_eq ?_
  · by_cases hsmall : r ≤ θ
    · have hz' : z ∈ offsets a m M (unpack k).1 := hk ▸ hz
      have hr' : reach t (unpack k).1 ≤ θ := by rw [← hk]; exact hsmall
      have heq := gain_near u p hj hm hu hn hv hz' hr' j
      have hρ : Real.exp d ≤ 1 := hk.symm ▸ (p.reach_near hj hm hu hz' hr').2
      have hsize : B₁ * r ≤ ↑(J*θ) := by
        rw [Nat.cast_mul]
        exact mul_le_mul ((Nat.le_ceil B₁).trans (Nat.cast_le.mpr (le_max_right ..)))
          (Nat.cast_le.mpr hsmall) (by positivity) (by positivity)
      refine Or.inl ⟨heq.trans (by rw [← hk]),(hnear l x j hsize hs).trans ?_⟩
      have hdec : ((4096*(r:ℝ))/↑(J*θ))^κ ≤ R :=
        near_decay hj hθ hs' hsmall hρ hη he (min_le_left ..)
      have h₄ : B₁ ≤ B := by unfold B; linarith
      have h₅ : D₁ ≤ D := by unfold D; linarith
      gcongr
    right
    by_cases hfar : 10000*K ≤ Real.exp d
    · right
      refine ⟨gain_far hK hfar,?_⟩
      have hbound := h₃ l x j ha' hK hθ' hceil hx
        (fun i j hij => by linarith [hd i j hij]) hfar hz hX hS h₀
      have hdec : (K / Real.exp d)^(1+ε) ≤ K * R :=
        far_decay ((one_le_inv₀ (by positivity)).mpr hs') hK hfar he hε
      have h₄ : B₃ ≤ B := by unfold B; linarith
      have h₅ : D₃ ≤ D := by unfold D; linarith
      exact hbound.trans (by gcongr; exact le_rfl)
    left
    have hr' := le_of_not_ge hsmall
    refine ⟨?_,middle_decay hθ hs' hr' hK (le_of_not_ge hfar) hη he⟩
    by_cases hzero : mask a m M hn v x j k z = 0
    · rw [hzero,zero_mul,abs_zero]
      have : 0 < N := zero_lt_one.trans_le hN
      positivity
    have ht := h₂ hθ hr' hd (fun i => hsep.trans_le (mask_distance hn hzero i)) hX.bounded hS l
    rw [abs_mul]
    refine (mul_le_mul hμ ht (abs_nonneg _) (zero_le_one.trans hN)).trans ?_
    have h₄ : B₂ ≤ B := by unfold B; linarith
    have h₅ : D₂ ≤ D := by unfold D; linarith
    have : 0 < N := zero_lt_one.trans_le hN
    gcongr
  · unfold allowance mass R θ
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
