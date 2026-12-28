module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Cluster

/-! Uniform cluster reduction for actual local configurations. All
terminal configurations lie inside the original ball enlarged by one,
with the same external dipole and separation exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Filter

def Short (P : FieldLaw 2) (Δ κ : ℝ) : Prop :=
  ∀ N : ℕ, ∀ a > (0:ℝ), ∀ α > (0:ℝ), ∃ (m : ℕ) (K : ℝ), 1 ≤ K ∧
    ∀ᶠ s : ℝ in atTop, Recurrence P Δ κ N s α a m K

variable {P : FieldLaw 2} {Δ κ a : ℝ}

theorem Short.uniform (h : Short P Δ κ) (hκ : 0 ≤ κ) (hΔ : Δ ≤ κ)
    (N : ℕ) (ha : 0 < a) :
    ∃ α K : ℝ, 0 < α ∧ 1 ≤ K ∧ ∀ᶠ s : ℝ in atTop,
      localClass P κ N s ⊆ Set.range (fun x : State N s α => x.val.value P κ) ∧
      Cluster (fun x : State N s α => product x.val.x) (fun x => x.val.value P κ)
        (fun x => Apart x.val.x s a) s α (depth N) K (s ^ (-(11:ℝ))) ∧
      ∀ x : State N s α, ∀ j, ‖x.val.x j‖ ≤ N+2 := by
  obtain ⟨α,hα,hi⟩ := isolation N ha
  obtain ⟨m,K,hK,hr⟩ := h N a ha α hα
  have hp := tendsto_rpow_atTop hα
  have ht := tendsto_rpow_atTop (show 0 < 5*α by positivity)
  refine ⟨α,K * ((2:ℝ)^κ)^(2*N),hα,one_le_mul_of_one_le_of_one_le hK
    (one_le_pow₀ (Real.one_le_rpow one_le_two hκ)),?_⟩
  filter_upwards [eventually_gt_atTop 1,hi,hr,hp.eventually_ge_atTop 2,
    hp.eventually_ge_atTop (2^(m+1)),hp.eventually_ge_atTop (2^(2*N*(2*N))),
    ht.eventually_ge_atTop (depth N / α)] with s hs his hrec hu hm hc hd
  exact ⟨covers hs α,cluster hα hs hκ hΔ hu hm hc hd his hrec,
    fun x => x.property.bounded hs hα hd⟩

/-- On every branch a single separated configuration controls the
original response. Its choice can depend on the original word. -/
theorem Short.separated (h : Short P Δ κ) (hκ : 0 ≤ κ) (hΔ : Δ ≤ κ)
    (N : ℕ) (ha : 0 < a) :
    ∃ C ≥ (1:ℝ), ∀ᶠ s : ℝ in atTop, ∀ v ∈ localClass P κ N s, ∃ x : Table N s,
      (∀ i, ‖x.x i‖ ≤ N+2) ∧ Apart x.x s a ∧
      |v| ≤ C * (|x.value P κ| + s ^ (-(11:ℝ))) := by
  obtain ⟨α,K,hα,hK,hu⟩ := h.uniform hκ hΔ N ha
  obtain ⟨m,hm⟩ := exists_nat_gt (depth N / α)
  have hd := (div_lt_iff₀' hα).mp hm
  have hk := one_le_pow₀ (n := m) hK
  refine ⟨K^m * (m+1),one_le_mul_of_one_le_of_one_le hk (by simp),?_⟩
  filter_upwards [hu,eventually_gt_atTop 1] with s hs hs' v hv
  obtain ⟨x,rfl⟩ := hs.1 hv
  have hp := zero_lt_one.trans hs'
  have hE : 0 ≤ s ^ (-(11:ℝ)) := by positivity
  obtain ⟨y,hy,hb⟩ := hs.2.1.terminal hs' hK hE hd x
  refine ⟨y.val,hs.2.2 y,hy,hb.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hk)
  nlinarith only [hE,abs_nonneg (y.val.value P κ),
    mul_nonneg (Nat.cast_nonneg m) (abs_nonneg (y.val.value P κ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
