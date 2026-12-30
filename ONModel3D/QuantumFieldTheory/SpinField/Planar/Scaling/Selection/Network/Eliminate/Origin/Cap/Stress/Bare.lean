module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed small width the short average of the report tensor may be
removed. The error in the price is a positive power of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable prediction prediction_smul)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Common.Stokes
open Response.Coarse (tendsto_spacing absorb)
open Law (half_floor Local)
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks} {A ρ : ℝ}

/-- The report tensor of width `ε` without any further average. -/
def tensor (W : Grid.Window) (ν : Grid.Law) (Y : Grid.Marks) (k : ℕ) (A : ℝ) (n : ℕ) (ε : ℝ) : Raw :=
  Grid.Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)

theorem bare_fits (hA : 0 ≤ A) (hρ : 0 < ρ) (b : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      Response.Root.Scale n A ε ∧ b * reportBox n A ε ≤ ⌊ρ*n⌋₊ := by
  have hw := (Response.Coarse.width_tends A).const_mul ((b:ℝ)*103)
  rw [mul_zero] at hw
  filter_upwards [Response.Root.coarse_scale hA,hw.eventually_le_const (half_pos hρ)] with ε hs hw
  filter_upwards [hs,half_floor hρ] with n s hn
  refine ⟨s,?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  have h₁ := mul_le_mul_of_nonneg_left (report_bounds s).2 (Nat.cast_nonneg (α := ℝ) b)
  have h₃ := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)
  push_cast
  linarith only [h₁,h₃,hn.2]

theorem bare_local (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, Local (tensor W ν Y k A n ε) ⌊ρ*n⌋₊ := by
  filter_upwards [bare_fits hA hρ 1] with ε h
  filter_upwards [h] with n hn
  obtain ⟨s,hf⟩ := hn
  have hv := net_translates hν W Y hk s.length s.depth
  rw [one_mul] at hf
  exact ⟨fun i j => (hv.original i j).bounded,
    fun i j => Stress.Fixed.dependsOn_box_mono hf (hv.original i j).support⟩

theorem bare (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ i j : Fin 3, (⌊ρ*n⌋₊:ℝ)^3 * prediction (fun σ =>
        (atWidth (Grid.Net.reading W ν Y k) A n ε - tensor W ν Y k A n ε) σ i j) ⌊ρ*n⌋₊ ≤
          C * ε^(1/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := Law.rough hν
  let D := Grid.entryPrice W k 2
  have hD : 0 < D := Grid.entryPrice_pos W hk 2
  refine ⟨C * (103^4+1) * D * (2/ρ),by positivity,?_⟩
  filter_upwards [bare_fits hA hρ 32,absorb zero_lt_one A 28,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with ε hf hc hε hε₁
  have hε₀ : 0 < ε := hε
  have ht : Tendsto (fun n : ℕ => reportBox n A ε) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    have hl : Tendsto (fun n : ℕ => (n:ℝ)*ε) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hε₀
    filter_upwards [hf,hl.eventually_ge_atTop (m:ℝ)] with n hn hm
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [(report_bounds hn.1).1,hm,Nat.cast_nonneg (α := ℝ) m]
  filter_upwards [hf,ht.eventually h,half_floor hρ] with n hn htr hn'
  obtain ⟨s,hr⟩ := hn
  intro i j
  let L := ⌊ρ*n⌋₊
  let l := radius (fun _ => ε) n
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn'.1
  have hL' : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hn'.2
  have hle : L ≤ n := (Nat.floor_le_floor
    (mul_le_of_le_one_left hn₀.le hu)).trans_eq (Nat.floor_natCast n)
  have hl : l ≤ reportBox n A ε := radius_le (g := fun _ => ε)
    s.depth hε₀ hε₁ (by norm_num : (1:ℝ) ≤ 102)
  have hl' : (l:ℝ) ≤ n*ε^8 := Nat.floor_le (by positivity)
  have hv := net_translates hν W Y hk s.length s.depth
  have hfit : 2 * (16*reportBox n A ε) ≤ L := by rw [← mul_assoc]; exact hr
  have hq := htr hv hl hfit i j
  have hzero : prediction (0 : Observable) L = 0 := by
    have h := prediction_smul 0 (0 : Observable) L
    simpa only [zero_smul,abs_zero,zero_mul] using h
  have hx := scaled_transfer (Y := 0) (X := ((fun σ => tensor W ν Y k A n ε σ i j) -
    (fun σ => smooth l (tensor W ν Y k A n ε) σ i j) : Observable)) s hε₁ hD hC (by exact_mod_cast hL') hle hl'
    (by rw [hzero,mul_zero,zero_add]; exact hq)
  rw [hzero,mul_zero,zero_add] at hx
  have hneg : prediction (fun σ =>
      (atWidth (Grid.Net.reading W ν Y k) A n ε - tensor W ν Y k A n ε) σ i j) L =
      prediction ((fun σ => tensor W ν Y k A n ε σ i j) -
        (fun σ => smooth l (tensor W ν Y k A n ε) σ i j) : Observable) L := by
    have h := prediction_smul (-1) ((fun σ => tensor W ν Y k A n ε σ i j) -
        (fun σ => smooth l (tensor W ν Y k A n ε) σ i j) : Observable) L
    rw [abs_neg,abs_one,one_mul,neg_one_smul,neg_sub] at h
    exact h
  rw [hneg]
  refine hx.trans ?_
  have hd : 0 < depth A ε := zero_lt_one.trans_le s.depth
  have hr' : (n:ℝ)/L ≤ 2/ρ := by
    rw [div_le_div_iff₀ hL' hρ]
    linarith only [hn'.2]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity)) ?_ (by positivity)
    (by positivity)
  simpa only [Real.rpow_one,Real.rpow_ofNat] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
