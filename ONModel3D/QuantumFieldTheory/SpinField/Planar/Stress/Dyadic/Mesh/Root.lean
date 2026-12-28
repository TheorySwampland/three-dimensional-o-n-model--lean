module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Parity
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local data for the comparison of two successive grids
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open Displacement

/-- Increment data in lattice units. The moment and prediction estimates
are all taken on the initial cube, before propagating to distant walls. -/
def RootBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (U : Network) (h : ℕ → ℝ) (A C γ c H q : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n → ∀ p : Part,
    let r := 2 * reportRadius h C A m
    let M := depth A (h m)
    let Z := probe U h A p m - probe U h A p n
    ∃ (E : Observable) (W : Site → Observable),
      Rerooted ν r Z E W (H * (length h m)⁻¹ ^ 3 * exp (-(c * M ^ γ))) ∧
      RootMoments ν r W (H * (length h m)⁻¹ ^ 3 * M ^ q)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {h : ℕ → ℝ} {A C γ c H q : ℝ}

theorem RootBound.increment (hb : RootBound ν U h A C γ c H q)
    {a δ : ℝ} (hh : ReportScaleBound h a δ)
    (ht : Tendsto (fun n : ℕ => n * h n) atTop atTop)
    (hA : 0 ≤ A) (hC : 0 < C) (hH : 0 < H)
    {a₀ a₁ C₀ C₁ : ℝ} (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (h₀ : 0 < C₀) (h₁ : 0 < C₁) :
    ∃ G : ℝ, 0 < G ∧ IncrementBound ν U h A C (min a₀ a₁) γ c G q := by
  obtain ⟨k, hk, hd⟩ := momentDecay_of_gains ho he h₀ h₁
  have hr := hh.tendsto_radius hC hA ht
  have hr' : Tendsto (fun m => 2 * reportRadius h C A m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hr
  let D := max C₀ C₁
  have hD : 0 < D := h₀.trans_le (le_max_left _ _)
  refine ⟨(D + 1) * H, by positivity, k, hk, ?_⟩
  filter_upwards [hb, eventually_forall_ge_atTop.mpr
    ((hr'.eventually hd).and (hh.positive.and (hh.tendsto_log.eventually_ge_atTop 0)))]
    with n hn hgood m hm hm' p
  obtain ⟨E, W, hX, hW⟩ := hn m hm hm' p
  obtain ⟨hdec, hp, hlog⟩ := hgood m hm
  change 0 ≤ Real.log (1 / h m) at hlog
  have hℓ : 0 ≤ length h m := mul_nonneg (Nat.cast_nonneg _) hp.le
  have hM : 0 < depth A (h m) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨E, W, ⟨hX.eq, hX.error, hX.readings, hX.cost.trans ?_⟩, ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_left hH.le (le_add_of_nonneg_left hD.le)
  intro s hs
  have hh' := hdec W _ hW s hs
  have hle : D * (H * (length h m)⁻¹ ^ 3 * depth A (h m) ^ q) ≤
      (D + 1) * H * (length h m)⁻¹ ^ 3 * depth A (h m) ^ q := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH.le)
      (by positivity)) (by positivity)
  exact ⟨hh'.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)),
    hh'.2.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
