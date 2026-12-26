module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Grid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Range
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Space

/-! A single lower threshold absorbs the shifts and the errors in both tangential coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset Filter


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b s X : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

structure Room (K : ℕ) (b X : ℝ) : Prop where
  ratio : 1 ≤ X
  index : (Position.room K b : ℝ) ≤ close X
  short : 3 * close X ≤ step X
  wide : 12 * top X ≤ far X

private theorem larger {p q : ℝ} (hp : p < q) (v : ℝ) :
    ∀ᶠ X : ℝ in atTop, v * X^p ≤ X^q := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop v)] with X hx h
  have hx' := zero_lt_one.trans_le hx
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx'.le p)).trans_eq
    (by rw [← Real.rpow_add hx',sub_add_cancel])

theorem threshold (K : ℕ) (b : ℝ) : ∃ N₀ : ℕ, ∀ X : ℝ, N₀ ≤ X → Room K b X := by
  have h : ∀ᶠ X : ℝ in atTop, Room K b X := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_rpow_atTop (by norm_num [baseExponent] : 0 < baseExponent)).eventually
        (eventually_ge_atTop (Position.room K b : ℝ)),
      larger (by norm_num [baseExponent] : baseExponent < 1/2000) 3,
      larger (by norm_num : (1/1000:ℝ) < 1/100) 12] with X h₀ h₁ h₂ h₃
    exact ⟨h₀,h₁,h₂,h₃⟩
  obtain ⟨v,hv⟩ := eventually_atTop.mp h
  exact ⟨⌈v⌉₊,fun X hX => hv X ((Nat.le_ceil v).trans hX)⟩

theorem Room.large (h : Room K b X) : 6 * close X + 6 * top X ≤ far X := by
  have h₁ : close X ≤ top X :=
    Real.rpow_le_rpow_of_exponent_le h.ratio (by norm_num [baseExponent])
  linarith [h.wide]

theorem Room.separated (h : Room K b X) : 4 * close X < far X := by
  linarith [close_one h.ratio,top_ge h.ratio,h.large]

theorem Room.offset (h : Room K b X) (W : ℕ) :
    (Position.gap W (Position.room K b) : ℝ) ≤ W * close X := by
  rw [Position.gap,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left h.index (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
