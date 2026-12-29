module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Definition

/-! Changing the center at a scale proportional to the separation
incurs a fixed exponential factor. The arbitrarily fast estimates
therefore persist after recentering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_mono amount_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {M q k p : ℕ} {K θ ρ : ℝ} {J H : List (Fin q)}
    {F G : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)}

def Moves (m : ℕ) (K : ℝ) (z : (Fin q → Site) → Site) : Prop :=
  ∃ D ≥ (0:ℝ), ∀ n y, Placed m K n y → ‖z y‖ ≤ D*(width m:ℝ)^n

theorem Moves.site (i : Fin q) : Moves m K (fun y => y i) := by
  refine ⟨max K 0,le_max_right ..,fun n y hy =>
    (hy.radius i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩

theorem Moves.sub {z w : (Fin q → Site) → Site} (hz : Moves m K z) (hw : Moves m K w) :
    Moves m K (fun y => z y - w y) := by
  obtain ⟨D,hD,hz⟩ := hz
  obtain ⟨E,hE,hw⟩ := hw
  refine ⟨D+E,add_nonneg hD hE,fun n y hy => ?_⟩
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hz n y hy) (hw n y hy))

theorem Moves.scale {z : (Fin q → Site) → Site} (hz : Moves m K z) :
    Moves m K (fun y => width m • z y) := by
  obtain ⟨D,hD,hz⟩ := hz
  refine ⟨(width m:ℝ)*D,by positivity,fun n y hy => ?_⟩
  rw [Critical.norm_site_smul (width_pos m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz n y hy) (Nat.cast_nonneg _)

variable {z : (Fin q → Site) → Site}

theorem Price.shift (h : Price v M K J (k+1) p θ 0 F) (hp : 2 ≤ p) (hz : Moves m K z) :
    Price v M K J k p (b^(k+1)*θ) 0 (fun f y => linear (S (z y)) (F f y)) := by
  obtain ⟨l,j,hj,C,hC,h⟩ := h
  obtain ⟨D,hD,hz⟩ := hz
  refine ⟨l,j,hj,4*2^k*(D+2)^(k+1)*C,by positivity,fun n hn y hy f B hB => ?_⟩
  have hb : (1:ℝ) ≤ b := Nat.one_le_cast.mpr (width_pos m)
  have hr : ‖z y‖+2 ≤ (D+2)*b^n := by
    rw [add_mul]
    exact add_le_add (hz n y hy)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hb))
  have he := shift_amount v M k hp (z y) (F f y)
  refine he.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr (k+1))
      (by positivity : (0:ℝ) ≤ 4*2^k)) (h n hn y hy f B hB) (amount_nonneg ..)
    (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow (b^(k+1)),← pow_mul,← pow_mul,Nat.mul_comm n]
  ring

theorem GrowthAt.shift (h : GrowthAt v M K J F) (hz : Moves m K z) :
    GrowthAt v M K J (fun f y => linear (S (z y)) (F f y)) := by
  intro k p hp
  obtain ⟨θ,hθ,he⟩ := h (k+1) p hp
  exact ⟨_,mul_pos (pow_pos (Nat.cast_pos.mpr (width_pos m)) _) hθ,he.shift hp hz⟩

theorem DecaysAt.shift (h : DecaysAt v M K J F) (hz : Moves m K z) :
    DecaysAt v M K J (fun f y => linear (S (z y)) (F f y)) := by
  intro k p hp θ hθ
  have hv : 0 < b^(k+1) := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  have he := (h (k+1) p hp _ (div_pos hθ hv)).shift hp hz
  rwa [mul_div_cancel₀ _ hv.ne'] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
