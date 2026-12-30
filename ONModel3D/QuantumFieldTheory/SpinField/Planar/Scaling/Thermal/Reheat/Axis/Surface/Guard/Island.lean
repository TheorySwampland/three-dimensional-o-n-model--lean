module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Classical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A thin unmeasured set surrounded by a record has small entropy
in the joint limit of the scale and the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Arm.Opening.Guard (Column cells choose_small bounded spot_place column_norm
  roof position_le flat_box flat_mem place_mem)

def IslandFor (F : ℝ → ℝ → Set ℂ) : Prop := ∀ s δ : ℝ, 0 < s → 0 < δ → ∃ w : ℝ, 0 < w ∧ Eventual fun β r =>
  ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
    M ⊆ layer n → X ⊆ layer n \ M → (∀ i ∈ X, position ω i ∈ F w r) →
    (∀ i ∈ layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) →
      record β n M X ≤ δ


/-- Both the straight and curved columns fit the same roof. -/
theorem island_for (F : ℝ → ℝ → Set ℂ) (L : ℝ)
    (hF : ∀ {r w : ℝ} {z : ℂ}, 0 ≤ r → w ≤ L → z ∈ F w r → ‖z‖ ≤ 3*r)
    (h : ∀ {s ε : ℝ}, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ w ≤ L ∧ Eventual fun β r =>
      ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
        M ⊆ layer n → X ⊆ layer n \ M → (∀ i ∈ X, position ω i ∈ F w r) →
        (∀ i ∈ layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) →
          Equator.Prior.cmi (sample β n) (flat M) (flat X) (flat (layer n \ (M ∪ X))) ≤ ε)
    (hm : Sheet.Moment) (ha : Small) : IslandFor F := by
  intro s δ hs hδ
  obtain ⟨p,C,hp,hC,hm⟩ := hm
  obtain ⟨C₀,hC₀,ha⟩ := ha p hp
  have hq : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one (by linarith only [hp])).mpr hp)
  let K := ⌈(4+s)/(s/64)⌉₊
  let A : ℝ := (2*(cells K).card : ℕ) * (1+C)
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hC])
  obtain ⟨ε,hε,he⟩ := choose_small hq (mul_nonneg hC₀ (show 0 ≤ 1+A by linarith only [hA])) hδ
  obtain ⟨w,hw,hw',d,hd,hl⟩ := h hs hε
  refine ⟨w,hw,min d (32/s),lt_min hd (by positivity),?_⟩
  filter_upwards [hl,eventually_ge_atTop (3:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 64] with r hr h₃ h₆₄ β hβ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  specialize hr β h₁
  have hms := (le_div_iff₀' hs).mp h₂
  intro ω hω
  have h₀ : 0 < r := by linarith only [h₃]
  filter_upwards [hr ω hω,eventually_ge_atTop ⌈(4+s)*r + 16*(s/64*r)⌉₊] with n hn hn'
  intro M X hM hX hc hd
  rcases X.eq_empty_or_nonempty with rfl|hX'
  · exact ((record_law β n).empty M hM).trans_le hδ.le
  have hx : X ⊆ layer n := hX.trans Finset.sdiff_subset
  have hb : ∀ i ∈ X, ‖place i‖ ≤ 3*r + 2 := fun i hi =>
    bounded hω rfl (by rw [spot_place]; exact hF h₀.le hw' (hc i hi))
  have h₆₄' : 64 ≤ s*r := h₆₄
  have hk : (4+s)*r ≤ K*(s/64*r) := by
    have h₁ : 4+s ≤ K*(s/64) :=
      (div_le_iff₀ (show 0 < s/64 by positivity)).mp (Nat.le_ceil ((4+s)/(s/64)))
    have h₂ := mul_le_mul_of_nonneg_right h₁ h₀.le
    linarith only [h₂]
  have hu := excess_moment (K := K) (ω := ω) (β := β) (hm β) hp hC h₆₄' hms hk h₃ (Nat.ceil_le.mp hn')
    hM hX hX' hb hd
  have hroof := roof (ρ := s/2*r) hM hX (by linarith only [h₆₄']) fun i hi j hj hij =>
    hd i hi j hj ((position_le ω i j).trans (hij.trans_eq (by ring)))
  have hz := hn M X hM hX hc hd
  have hz' : 0 ≤ Equator.Prior.cmi (sample β n) (flat M) (flat X) (flat (layer n \ (M ∪ X))) :=
    Volume.cmi_nonneg β (flat_box hM) (flat_box hx) (flat_box Finset.sdiff_subset)
      (Finset.disjoint_left.mpr fun x h₁ h₂ => by
        obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₁
        exact (Finset.mem_sdiff.mp (place_mem.mp h₂)).2 (Finset.mem_union_right _ hi))
  refine (ha β n M X _ _ hroof A hA hu).trans (le_trans ?_ he)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min zero_le_one hz')
    ((min_le_right ..).trans hz) hq.le) (mul_nonneg hC₀ (by linarith only [hA]))

abbrev Island : Prop := IslandFor Column

theorem island (h : Slit) (hm : Sheet.Moment) (ha : Small) : Island :=
  island_for Column 1 (fun hr hw hz => column_norm hr hw hz) (classical h) hm ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
