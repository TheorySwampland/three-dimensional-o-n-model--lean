module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-! # Uniform comparisons for every sufficiently small admissible fraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured

variable {ν : Law} {g : ℕ → ℝ} {A C γ c H p T a₀ a₁ C₀ C₁ : ℝ}
    {k n m : ℕ}

/-- An adjacent step of size t is valid at any wall within a factor T,
provided that T times the retained power of t is sufficiently small. -/
def Nearby (U : Network) (g : ℕ → ℝ) (A δ G τ : ℝ) (n m : ℕ) : Prop :=
  ∀ (L : ℕ) (T : ℝ), 1 ≤ T → (L:ℝ) ≤ T*m → (m:ℝ) ≤ T*L → T * g m ^ δ ≤ τ →
    total (reading U g A m - reading U g A n) L ≤ G * T^27 * g m ^ δ

/-- The only endpoint information still varying with the grids is
the undifferentiated increment, with its two parity estimates. -/
def Uniform (ν : Law) (U : Network) (A C γ c H p : ℝ) : Prop :=
  ∃ δ G τ L₀ : ℝ, 0 < δ ∧ 0 < G ∧ 0 < τ ∧ 8 ≤ L₀ ∧
    ∀ (n m : ℕ) (g : ℕ → ℝ), Adjacent g n m → L₀ ≤ length g m →
      g m ≤ τ → PairRoot ν U g A C γ c H p n m → Nearby U g A δ G τ n m

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (h₀ : 0 < C₀) (h₁ : 0 < C₁) :
    ∃ (J F : ℝ) (b : ℕ), 0 < J ∧ 0 < F ∧
      ∀ᶠ w in atTop, Comparison ν J (max C₀ C₁) (min a₀ a₁) F b w := by
  obtain ⟨J,hJ,hb⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨F,hF,hf⟩ := hd.transfersL2 hν (predictionComparison ht) (by norm_num : (0:ℝ) ≤ 16)
  obtain ⟨b,_,hg⟩ := momentDecay_of_gains ho he h₀ h₁
  refine ⟨J,F,b,hJ,hF,?_⟩
  have hr : Tendsto (reach b) atTop atTop :=
    tendsto_atTop_mono (fun w => (by
      exact (Nat.le_mul_of_pos_left w (by decide : 0 < 20)).trans (reach_lower b w).1)) tendsto_id
  filter_upwards [hg, hr.eventually (eventually_transfer hf)] with w hw hv
  exact ⟨hb,hw,hv⟩

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (W : Window) (Y : Marks) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hC : 102 ≤ C)
    (hγ : 1 < A*γ) (hc : 0 < c) (hH : 0 < H) (p : ℝ) :
    Uniform ν (Net.reading W ν Y k) A C γ c H p := by
  obtain ⟨J,F,b,hJ,hF,hb⟩ := comparison hν ht hd ho he h₀ h₁
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let K := max C₀ C₁
  let e := min a₀ a₁
  let ε := min e 1
  let q := max 24 p
  have hK : 0 < K := h₀.trans_le (le_max_left ..)
  have hε : 0 < ε := lt_min (lt_min ha₀ ha₁) one_pos
  have hε' : ε ≤ 1 := min_le_right _ _
  have hD := zero_lt_one.trans_le (ratio_one hC b)
  obtain ⟨τ,hτ,hs⟩ := small hγ hc hε hε' q
  have hG : 0 < constant F C J K H e (gridCost W k) b := by
    have hcost := gridCost_pos W hk
    have hrate := Displacement.rate_pos
    have hs' := stepCost_pos
    have hm := shiftCost_pos cost_pos e
    unfold constant pairCost shiftPrice mirrorCost
    positivity
  refine ⟨ε/2,_,min τ (1 / (2 * ratio C b)),max 8 N,half_pos hε,hG,by positivity,
    le_max_left ..,?_⟩
  intro n m g ha hℓ hu hx L T hT hL hL' hmin
  obtain ⟨h₈,hN'⟩ := max_le_iff.mp hℓ
  obtain ⟨hg,hcut,hpow,hsmall⟩ := hs _ ⟨ha.fine, (le_min_iff.mp hu).1⟩
  have hM := depth_one hA ha.fine hg
  have hr := room hC hM h₈ hT hL' hsmall (le_min_iff.mp hmin).2
  have hw := Nat.cast_le.mp (hN'.trans (support_le hC hM h₈))
  exact step hν W Y hk ha hA hC (le_max_left 24 p) (le_max_right 24 p)
    h₈ hε (min_le_left ..) hε' hJ hK hH hF (hN _ hw) hx hcut hpow hr hT hL hL'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
