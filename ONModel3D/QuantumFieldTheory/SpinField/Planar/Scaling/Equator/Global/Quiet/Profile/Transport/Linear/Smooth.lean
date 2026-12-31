module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The averaging estimate on the short wall. Keep the
wall's own cubic scale until contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}
open Rigid.Special.WallFilter
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law
variable {A α κ K D : ℝ} {k r : ℕ} {R : Finset Site}
    {F G : Site → Observable}

open Selection.Observation.Estimate.Discrete
open Stokes (scaled_transfer reportBox)
open Grid (entryPrice entryPrice_pos)
open Linear (Entries)

theorem inner_ratio (hr : Room n) : (n:ℝ)/inner n ≤ 2048 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr.inner_pos)]
  exact_mod_cast (show n ≤ 2048*inner n from by have := hr.cover; omega)

theorem smooth_error (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let g := reportScale α κ
      let V := Grid.Net.reading W ν H k
      let U := Mesh.sample V g A n
      let Y := Change.reading V g A n
      Entries (inner n) (U-Y) (C * g n^(1/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := rough hν
  let D := entryPrice W k 2
  have hD : 0 < D := entryPrice_pos W hk 2
  have hh := reportScale_bound hp.alpha hp.kappa
  refine ⟨C * (103^4 + 1) * D * 2048,by positivity,?_⟩
  filter_upwards [scales hp hA,room,reach_fits hp hA (by norm_num : (0:ℝ) < 1/256) 32,
    (reach_tends hp hA).eventually h,absorb_depth hh one_pos A 28] with n s ht hr htr hc g V U Y
  let h := g n
  let l := Change.radius g n
  let r := reportBox n A h
  have hh' : 0 < h := s.spacing
  have hu : h ≤ 1 := reportScale_le_one ..
  have hl : l ≤ r := Change.radius_le (g := g) s.depth hh' hu (by norm_num : (1:ℝ) ≤ 102)
  have hl' : (l:ℝ) ≤ n*h^8 := Nat.floor_le (by positivity)
  have hv := Change.net_translates hν W H hk s.length s.depth
  have hfit : 2 * (16*r) ≤ inner n := by rw [← mul_assoc]; exact hr
  have hf : r+l ≤ inner n := by omega
  have hx := Change.reading_data (g := g) (A := A) hν W H hk s.length s.depth
  have hs (i j) : DependsOn (fun σ => Y σ i j) (box (inner n) : Set Site) :=
    dependsOn_box_mono hf (hv.average l i j).support
  refine ⟨fun i j => (hv.original i j).bounded.sub (hx.bounded i j),?_,?_⟩
  · intro i j σ τ e
    exact congrArg₂ (· - ·)
      (dependsOn_box_mono (show r ≤ inner n by omega) (hv.original i j).support e) (hs i j e)
  intro i j
  have hq := htr hv hl hfit i j
  have hzero : prediction (0 : Observable) (inner n) = 0 := by
    simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 (0 : Observable) (inner n)
  have hn : inner n ≤ n := by have := ht.inner_le; omega
  have hz := scaled_transfer (Y := 0)
    (X := ((fun σ => U σ i j) - (fun σ => Y σ i j) : Observable)) s hu hD hC ht.inner_pos hn hl'
    (by rw [hzero,mul_zero,zero_add]; exact hq)
  rw [hzero,mul_zero,zero_add] at hz
  have hm : 1 ≤ depth A h := s.depth
  refine hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left (inner_ratio ht) (by positivity)) ?_
    (by positivity) (by positivity))
  simpa only [Real.rpow_one,Real.rpow_ofNat] using hc

def array (n : ℕ) (U : Raw) (T : Site → Stress.Tensor) (a : Site) : Observable :=
  (n:ℝ)^3 • (fun σ => contraction (T a) (U σ) : Observable)

theorem array_sub (n : ℕ) (U V : Raw) (T : Site → Stress.Tensor) :
    array n (U-V) T = array n U T - array n V T := by
  funext a σ
  simp only [array,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,contraction,Matrix.sub_apply,
    mul_sub,Finset.sum_sub_distrib]

theorem array_fee {U : Raw} {T : Site → Stress.Tensor} (hr : Room n)
    (hD : 0 ≤ D) (hu : Entries (inner n) U D)
    (hK : 0 ≤ K) (hT : ∀ a, ∀ i j, |T a i j| ≤ K) :
    Fee n (array n U T) (2048^3 * (9*D*K)) := by
  have hi := hr.inner_pos
  refine ⟨fun a => (hu.contract (T a)).1.smul _,fun a _ _ e =>
    congrArg ((n:ℝ)^3 * ·) ((hu.contract (T a)).2 e),?_⟩
  intro a _
  rw [array,prediction_smul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  refine (mul_le_mul_of_nonneg_left
    (Stokes.contracted U (T a) hK hi (hT a) hu.bounded hu.price)
    (by positivity : 0 ≤ (n:ℝ)^3)).trans ?_
  rw [show (n:ℝ)^3 * (9*D*K/(inner n:ℝ)^3) = ((n:ℝ)/inner n)^3 * (9*D*K) by field_simp]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inner_ratio hr) _)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
