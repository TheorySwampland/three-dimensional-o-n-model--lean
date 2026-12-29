module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Jump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A symmetric secant estimate with the exact rounded length.
The central difference and the forward jump use one reflection radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid hiding cost
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open Shell (mirror mirror_nonneg)
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {A ρ : ℝ}

private theorem physical {n r s : ℕ} {u B J D : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hB : 0 < B)
    (hn : 0 < (n:ℝ)) (hr : u*n ≤ 2*(r:ℝ)) (hr' : (r:ℝ) ≤ u*n)
    (hs : ρ*n ≤ 2*(s:ℝ))
    (he : |J - r*D| ≤ 6*cost*((r:ℝ)/s)^2 * (B / (n:ℝ)^3)) :
    |(n:ℝ)^4 * D - (n:ℝ)^3 * J / ((r:ℝ)/n)| ≤ 2 * (6*cost*(2/ρ)^2*B) * u := by
  have hp : 0 < (s:ℝ) := by linarith only [hs,mul_pos hρ hn]
  have hratio : (r:ℝ)/s ≤ u*(2/ρ) := by
    rw [div_le_iff₀ hp,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hρ]
    nlinarith only [mul_le_mul_of_nonneg_right hr' hρ.le,
      mul_le_mul_of_nonneg_left hs hu.le]
  have hx := cost_pos
  have hl := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2)
      (by positivity : 0 ≤ 6*cost)) (by positivity))
  have hr₀ : 0 < (r:ℝ) := by linarith only [hr,mul_pos hu hn]
  have hd : (n:ℝ)/r ≤ 2/u := by
    rw [div_le_div_iff₀ hr₀ hu,mul_comm]
    exact hr
  have hdif : (n:ℝ)^4 * D - (n:ℝ)^3 * J / ((r:ℝ)/n) =
      (n:ℝ)^3 * ((n:ℝ)/r) * (r*D-J) := by
    field_simp
  rw [hdif,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)^3 * ((n:ℝ)/r)),abs_sub_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hl
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

private theorem grid {u : ℝ} (hu : 0 < u) (hl : u ≤ ρ/16) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      let r := ⌊u*n⌋₊
      let q := ⌊ρ/16*n⌋₊
      let s := ⌊ρ*n⌋₊
      0 < (n:ℝ) ∧ 0 < r ∧ r ≤ q ∧ 8*q ≤ s ∧ u*n ≤ 2*(r:ℝ) ∧
        (r:ℝ) ≤ u*n ∧ ρ*n ≤ 2*(s:ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hu).eventually_ge_atTop 1]
    with n hn
  intro r q s
  have hl' := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have hh : 1 ≤ u*n := hn
  have hr : u*n/2 < (r:ℝ) := Nat.div_two_lt_floor hh
  have hs : ρ*n/2 < (s:ℝ) := Nat.div_two_lt_floor (by linarith only [hh,hl'])
  refine ⟨pos_of_mul_pos_right (zero_lt_one.trans_le hh) hu.le,
    Nat.cast_pos.mp (by linarith only [hh,hr] : (0:ℝ) < r),Nat.floor_mono hl',?_,
    by linarith only [hr],Nat.floor_le (by positivity),by linarith only [hs]⟩
  apply Nat.le_floor
  have hq : (q:ℝ) ≤ ρ/16*n := Nat.floor_le (by positivity)
  push_cast
  linarith only [hq,hh,hl']

theorem secant (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)
      ∀ j, |(n:ℝ)^4 * mirror ν (divergence U j) ⌊ρ*n⌋₊ -
        (n:ℝ)^3 * mirror ν (jump U j ⌊u*n⌋₊) ⌊ρ*n⌋₊ / ((⌊u*n⌋₊:ℝ)/n)| ≤ C*u := by
  filter_upwards [Smooth.layout hA (by positivity : 0 < ρ/16), Response.Coarse.positive,
    Response.Coarse.depth_pos A] with ε he hε hd
  let B := entryPrice W k 2 * ε⁻¹^3 * depth A ε^24
  have hB : 0 < B := by
    have := entryPrice_pos W hk 2
    unfold B
    positivity
  have := cost_pos
  refine ⟨2 * (6*cost*(2/ρ)^2*B),by positivity,?_⟩
  filter_upwards [Response.Coarse.positive,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (by positivity : 0 < ρ/16))] with u hu hu'
  filter_upwards [he,grid hu hu' hρ] with n hn hg
  intro U j
  obtain ⟨_,hℓ,hM,_,hr,_⟩ := hn
  obtain ⟨hn',h₁,h₂,h₃,h₄,h₅,h₆⟩ := hg
  have hc := (net_translates hν W Y hk hℓ hM).original
  have hx (i j : Fin 3) : InBox ν ⌊ρ/16*n⌋₊ (fun σ => U σ i j) :=
    (hc i j).inBox.enlarge (by omega)
  have hy (i j : Fin 3) :
      mirror ν (fun σ => U σ i j) (⌊ρ*n⌋₊ / 2) ≤ B / (n:ℝ)^3 := by
    refine (Displacement.Odd.mirror_second hν (hc i j).bounded _).trans ?_
    simp only [sq_abs]
    refine (Real.sqrt_le_iff.mpr ⟨(hc i j).nonneg,(hc i j).moment ν (Or.inl rfl)⟩).trans_eq ?_
    unfold B
    field_simp
  exact physical hu hρ hB hn' h₄ h₅ h₆
    (long_error hν hx h₁ h₂ h₃ hy j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
