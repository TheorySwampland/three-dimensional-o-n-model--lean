module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounded boxes and the local charge at a fixed positive mesh.
The lattice threshold is allowed to depend on that mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change
open Mesh Mesh.Grid
open Displacement (InBox rate rate_pos)
open Shell (mirror mirror_nonneg)
open scoped Topology

variable {ν : Mesh.Grid.Law} {k : ℕ} {A ρ : ℝ}

private theorem absorb (A C : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, C * (t^4 * depth A t^24) ≤ ρ := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (ht.pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  filter_upwards [Response.Coarse.absorb (by norm_num : (0:ℝ) < 4) A 24,
    he.eventually_le_const hρ] with t hb hc
  by_cases hp : 0 ≤ C
  · norm_num only [Real.rpow_ofNat,show (4:ℝ)/2 = 2 by norm_num] at hb
    exact (mul_le_mul_of_nonneg_left hb hp).trans hc
  have hm : 0 ≤ t^4 * depth A t^24 := by positivity
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hm).trans hρ.le

private theorem rounded {t M : ℝ} {n : ℕ} (ht : 0 < t)
    (hn : 32 ≤ ρ * (n:ℝ)) (hs : 102 * (t*M) ≤ ρ/32)
    (h₇ : 1 ≤ M) (hu : t ≤ 1) :
    let r := Net.reach (n*t) M
    let l := ⌊n*t^8⌋₊
    let s := ⌊ρ*n⌋₊
    let h := ⌊ρ/2*n⌋₊
    0 < s ∧ 8*r ≤ s ∧ 8*l ≤ s ∧ r+1 ≤ h ∧ h+l ≤ s ∧ ρ*n ≤ 2*(s:ℝ) := by
  intro r l s h
  have h₁ : ρ*n < (s:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : ρ/2*n < (h:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : (h:ℝ) ≤ ρ/2*n := Nat.floor_le (by linarith only [hn])
  have h₄ : (r:ℝ) < 102 * (n*t) * M + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₅ : 102 * (n*t) * M ≤ (ρ*n)/32 :=
    (show 102 * (n*t) * M = 102 * (t*M) * n by ring).le.trans
      ((mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring))
  have h₆ : (l:ℝ) ≤ n*t := (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*t^8)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le hu (by decide : 8 ≠ 0)) (Nat.cast_nonneg _))
  have h₈ : (l:ℝ) ≤ 102 * (n*t) * M :=
    h₆.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 102)).trans
      (le_mul_of_one_le_right (by positivity) h₇))
  refine ⟨?_,?_,?_,?_,?_,by linarith only [hn,h₁]⟩
  · exact_mod_cast (show 0 < (s:ℝ) by linarith)
  · exact_mod_cast (show 8*(r:ℝ) ≤ (s:ℝ) by linarith)
  · exact_mod_cast (show 8*(l:ℝ) ≤ (s:ℝ) by linarith)
  · exact_mod_cast (show (r:ℝ)+1 ≤ (h:ℝ) by linarith)
  exact_mod_cast (show (h:ℝ)+(l:ℝ) ≤ (s:ℝ) by linarith)

theorem layout (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let r := Net.reach (n*t) (depth A t)
      let l := ⌊n*t^8⌋₊
      let s := ⌊ρ*n⌋₊
      let h := ⌊ρ/2*n⌋₊
      0 < t ∧ 4 ≤ n*t ∧ 1 ≤ depth A t ∧
      0 < s ∧ 8*r ≤ s ∧ 8*l ≤ s ∧ r+1 ≤ h ∧ h+l ≤ s ∧ ρ*n ≤ 2*(s:ℝ) := by
  have he := (Response.Coarse.width_tends A).const_mul 102
  rw [mul_zero] at he
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht₀, (ge_mem_nhds (show (0:ℝ) < 1 from one_pos)).filter_mono nhdsWithin_le_nhds,
    he.eventually_le_const (div_pos hρ (by norm_num : (0:ℝ) < 32))] with t ht hu hs
  have hp : 0 < t := ht
  have hd := depth_one hA hp hu
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hρ).eventually_ge_atTop 32] with n hn hr
  exact ⟨hp,hn,hd,rounded hp hr hs hd hu⟩

theorem bill {C : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (A : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n s : ℕ,
      0 < t → 0 < n*t → 0 < s → ρ*n ≤ 2*(s:ℝ) →
      (3*rate*⌊n*t^8⌋₊ / (s:ℝ)) *
        (C * (n*t)⁻¹ ^ 3 * depth A t ^ 24) ≤ t / (n:ℝ)^3 := by
  filter_upwards [absorb A (6*rate*C) hρ] with t ht n s hp hn hs hb
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left hn hp.le
  have hs' := Nat.cast_pos (α := ℝ) |>.mpr hs
  have hr := rate_pos
  have hc : 3 * rate * C * (⌊n*t^8⌋₊ : ℝ) * depth A t ^ 24 ≤ s * t^4 := by
    calc
      _ ≤ 3 * rate * C * (n*t^8) * depth A t ^ 24 := by
        gcongr
        exact Nat.floor_le (by positivity)
      _ = (6*rate*C*(t^4*depth A t^24))*n/2*t^4 := by ring
      _ ≤ ρ*n/2*t^4 := by gcongr
      _ ≤ s*t^4 := mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
  field_simp
  linarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth
end
