module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Roll.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Roll.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the physical averaging radius before taking the lattice limit.
The derivative price depends on that radius. The scalar price does not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll

open Filter Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Displacement (step step_mem add_mem negative_mem InBox)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_smul shift_sub shift_shift shift_comm)
open scoped Topology

variable {ν : Grid.Law} {s U : ℝ} {X Y : Observable} {r m n l : ℕ} {k i : Fin 3}

open Thermal.Exclusion.Detection.Mixing (Priced)
open Shell (mirror)
open WallFilter.Table (room)

variable {δ : ℝ} {u : Filter ℕ} {R : ℕ → ℝ}

private theorem geometry (hδ : 0 < δ) (hδ' : δ < 1/128) (hs : 128 ≤ s)
    (hm : 1 ≤ δ*s) :
    0 < ⌊s⌋₊ ∧ 0 < ⌊δ*s⌋₊ ∧ 3*⌊δ*s⌋₊+1 ≤ room ⌊s⌋₊ ∧
    room ⌊s⌋₊+⌊δ*s⌋₊+⌊δ*s⌋₊+⌊δ*s⌋₊ ≤ ⌊s/4⌋₊ ∧
    (⌊δ*s⌋₊:ℝ)/⌊s⌋₊ ≤ 2*δ ∧ s/⌊δ*s⌋₊ ≤ 2/δ := by
  have hp : 0 < ⌊s⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hp' := Nat.floor_pos.mpr hm
  have hs' : 0 < s := by linarith
  have h₁ := Nat.floor_le (mul_pos hδ hs').le
  have hr : 3*⌊δ*s⌋₊+1 ≤ room ⌊s⌋₊ := by
    rw [room,Nat.le_div_iff_mul_le (by decide)]
    apply Nat.le_floor
    push_cast
    linarith only [hs,h₁,mul_lt_mul_of_pos_right hδ' hs']
  refine ⟨hp,hp',hr,?_,?_,?_⟩
  · have hn : 2*room ⌊s⌋₊ ≤ ⌊s/4⌋₊ := by
      have he : 16 * (room ⌊s⌋₊:ℝ) ≤ (⌊s⌋₊:ℝ) := by
        exact_mod_cast (Nat.mul_div_le ⌊s⌋₊ 16)
      apply Nat.le_floor
      push_cast
      linarith only [he,Nat.floor_le hs'.le,hs']
    omega
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
    have he : s ≤ 2*(⌊s⌋₊:ℝ) := by linarith only [hs,Nat.lt_floor_add_one s]
    exact h₁.trans ((mul_le_mul_of_nonneg_left he hδ.le).trans_eq (by ring))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp') hδ,mul_comm s]
  have he : (1:ℝ) ≤ ⌊δ*s⌋₊ := by exact_mod_cast hp'
  linarith only [he,Nat.lt_floor_add_one (δ*s)]

theorem room_large (hs : Tendsto R u atTop) : Tendsto (fun i => room ⌊R i⌋₊) u atTop := by
  have hr : Tendsto room atTop atTop := le_of_eq (map_div_atTop_eq_nat 16 (by decide))
  exact hr.comp (tendsto_nat_floor_atTop.comp hs)

theorem scaled (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Tendsto R u atTop) (hU : 0 < U) :
    ∃ D > (0:ℝ), ∃ E > (0:ℝ), ∀ δ > (0:ℝ), δ < 1/128 →
      ∀ X : ℕ → Observable, Priced u (fun i => room ⌊R i⌋₊) X U →
        ∃ Y : ℕ → Observable, (∀ᶠ i in u, Fee (R i) (D + 2*(2/δ)*D) (Y i)) ∧
          Priced u (fun i => ⌊R i⌋₊) Y D ∧ ∀ᶠ i in u, ∀ q : ℕ, 18*⌊R i⌋₊ ≤ q →
            mirror ν (X i-Y i) q ≤ E*δ := by
  obtain ⟨D,hD,hd⟩ := stable ht hU
  obtain ⟨E,hE,he⟩ := close hν ht hD
  refine ⟨D,hD,E*2,by positivity,fun δ hδ hδ' X hX => ?_⟩
  let Y i := block ⌊δ*R i⌋₊ (X i)
  have hall : ∀ᶠ i in u, Fee (R i) (D + 2*(2/δ)*D) (Y i) ∧
      prediction (Y i) ⌊R i⌋₊ ≤ D ∧ ∀ q : ℕ, 18*⌊R i⌋₊ ≤ q → mirror ν (X i-Y i) q ≤ E*2*δ := by
    filter_upwards [hs.eventually_ge_atTop 128,(hs.const_mul_atTop hδ).eventually_ge_atTop 1,
      (room_large hs).eventually hd,hX] with i hi hm h₀ hx
    obtain ⟨hp,hp',hr,hr',hm',hk⟩ := geometry hδ hδ' hi hm
    have h3 : 3*room ⌊R i⌋₊ ≤ ⌊R i⌋₊ := by unfold room; omega
    have hv := h₀ _ h3 _ hx.1 hx.2.1 hx.2.2
    have hb := hv.block_price hx.1 hp' hr
    have hin := Displacement.inBox_bounded ν hx.1 hx.2.1
    refine ⟨⟨block_bounded hx.1 _,dependsOn_box_mono hr' (block_inside hν hin _).dependsOn,
      hb.trans (le_add_of_nonneg_right (by positivity)),fun k => ?_⟩,hb,fun q hq => ?_⟩
    · refine (hv.grad_price hx.1 hp' hr (by linarith : 0 ≤ R i) k).trans ?_
      exact le_add_of_nonneg_of_le hD.le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk (by norm_num)) hD.le)
    exact (he hp (by omega) hq hp' hr hx.1 hin hv).trans
      ((mul_le_mul_of_nonneg_left hm' hE.le).trans_eq (mul_assoc E 2 δ).symm)
  refine ⟨Y,hall.mono fun _ h => h.1,?_,hall.mono fun _ h => h.2.2⟩
  filter_upwards [hall,hs.eventually_ge_atTop 0] with i hi hs'
  exact ⟨hi.1.bounded,hi.1.scalar_box hs',hi.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll
end
