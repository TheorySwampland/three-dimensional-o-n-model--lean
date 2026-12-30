module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A bound for the effect of the lattice average, and a separate bound
for multiplying the nine averaged entries by errors of order one mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open QFTInfra.LatticeMaximalCorrelation (shift)
open Filter
open Selection.Network.Eliminate.Origin.Cap.Law
open Selection.Observation.Estimate.Discrete
open Stokes (scaled_transfer reportBox)
open Grid (entryPrice entryPrice_pos)

variable {ν : Grid.Law} {α κ A D h : ℝ} {k n : ℕ}

private theorem mesh_size (hp : Parameters α κ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n * (reportScale α κ n)^28 := by
  let δ := 1/200 * (α/20) * κ
  have hd : δ < 1 := by
    have h := mul_le_mul_of_nonneg_left hp.kappa_lt.le hp.alpha.le
    unfold δ
    linarith only [h,hp.alpha_le]
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp ht
  filter_upwards [hu.eventually_ge_atTop 28,ht.eventually_gt_atTop 0,eventually_gt_atTop 0,
    reportScale_upper hp.alpha hp.kappa] with n h₁ h₂ hn h₃
  change 0 < Real.log (n:ℝ) at h₂
  have h := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg h₂.le δ)
  change 28 * Real.log (n:ℝ)^δ ≤ Real.log (n:ℝ)^(1-δ) * Real.log (n:ℝ)^δ at h
  rw [← Real.rpow_add h₂,sub_add_cancel,Real.rpow_one] at h
  rw [one_div,Real.log_inv] at h₃
  have hh := reportScale_pos α κ n
  rw [← Real.log_le_log_iff one_pos (by positivity),Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  linarith only [h,h₃]

private theorem cost_le (s : Response.Root.Scale n A h) (hD : 0 < D)
    (hm : 1 ≤ n*h^28) :
    (n:ℝ)^3 * (D * (n*h)⁻¹^3 * depth A h^24) ≤ D * n * h := by
  have hn := s.positive
  have hh := s.spacing
  have hM := s.depth
  have ht : depth A h ≤ h⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ hh]
    linarith only [s.small]
  calc
    _ ≤ (n:ℝ)^3 * (D * (n*h)⁻¹^3 * h⁻¹^24) := by gcongr
    _ = D * h * (h^28)⁻¹ := by field_simp
    _ ≤ D * h * n := mul_le_mul_of_nonneg_left
      ((inv_le_iff_one_le_mul₀ (by positivity)).mpr hm) (by positivity)
    _ = _ := by ring

theorem entries (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let g := reportScale α κ
      let V := Grid.Net.reading W ν H k
      let U := Mesh.sample V g A n
      let Y := Change.reading V g A n
      Entries n (U-Y) (C * g n^(1/2:ℝ)) ∧
        Entries n Y (entryPrice W k 2 * n * g n) ∧ (∀ σ, (Y σ).IsSymm) := by
  obtain ⟨C,hC,h⟩ := rough hν
  let D := entryPrice W k 2
  have hD : 0 < D := entryPrice_pos W hk 2
  have hh := reportScale_bound hp.alpha hp.kappa
  refine ⟨C * (103^4 + 1) * D,by positivity,?_⟩
  filter_upwards [scales hp hA,mesh_size hp,reach_fits hp hA one_pos 32,
    (reach_tends hp hA).eventually h,absorb_depth hh one_pos A 28] with n s ht hr htr hc g V U Y
  let h := g n
  let l := Change.radius g n
  let r := reportBox n A h
  have hn := s.positive
  have hh' : 0 < h := s.spacing
  have hu : h ≤ 1 := reportScale_le_one ..
  have hl : l ≤ r := Change.radius_le (g := g) s.depth hh' hu (by norm_num : (1:ℝ) ≤ 102)
  have hl' : (l:ℝ) ≤ n*h^8 := Nat.floor_le (by positivity)
  have hv := Change.net_translates hν W H hk s.length s.depth
  simp only [one_mul,Nat.floor_natCast] at hr
  have hfit : 2 * (16*r) ≤ n := by rw [← mul_assoc]; exact hr
  have hf : r+l ≤ n := by omega
  have hx := Change.reading_data (g := g) (A := A) hν W H hk s.length s.depth
  have hs (i j) : DependsOn (fun σ => Y σ i j) (box n : Set Site) :=
    dependsOn_box_mono hf (hv.average l i j).support
  refine ⟨⟨fun i j => (hv.original i j).bounded.sub (hx.bounded i j),?_,?_⟩,
    ⟨hx.bounded,hs,?_⟩,hx.symm⟩
  · intro i j σ τ e
    exact congrArg₂ (· - ·)
      (dependsOn_box_mono (show r ≤ n by omega) (hv.original i j).support e) (hs i j e)
  · intro i j
    have hq := htr hv hl hfit i j
    have hzero : prediction (0 : Observable) n = 0 := by
      simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 (0 : Observable) n
    have hz := scaled_transfer (Y := 0)
      (X := ((fun σ => U σ i j) - (fun σ => Y σ i j) : Observable)) s hu hD hC hn le_rfl hl'
      (by rw [hzero,mul_zero,zero_add]; exact hq)
    rw [hzero,mul_zero,zero_add,div_self (by positivity : (n:ℝ) ≠ 0),mul_one] at hz
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Real.rpow_one,Real.rpow_ofNat] using hc
  intro i j
  have hy := hv.average l i j
  exact (mul_le_mul_of_nonneg_left ((prediction_le_integral hn hy.bounded.1
    (hy.bounded.integrable _)).trans (Change.free_le hy hf)) (by positivity : 0 ≤ (n:ℝ)^3)).trans
      (cost_le s hD ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
