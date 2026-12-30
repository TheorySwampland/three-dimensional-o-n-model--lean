module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radius for reopening an omitted Gaussian site fits at both
walls, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {i u : ℕ}

def reopen (i : ℕ) :=
  nearRadius t.r N t.α (step t.J) 1024 (t.height i)

def extent (i : ℕ) := Scale.radius t.r N (t.height (i+1))

theorem reopen_pos (hr : 1024 * N^t.σ ≤ t.r) (i : ℕ) : 1 ≤ t.reopen i :=
  (t.resolution.near (by norm_num) hr (Past.height_nonneg t i)).1

theorem reopen_bound (i : ℕ) :
    1024 * t.reopen i ≤ Scale.radius t.r N (t.height i - t.σ) := by
  have hn := t.size.base
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 1024)).mp (Nat.floor_le (by
    positivity))

theorem reopen_small (i : ℕ) :
    1024 * t.reopen i ≤ Scale.radius t.r N (t.height i) :=
  (t.reopen_bound i).trans (radius_mono _ t.size.one (sub_le_self _ t.resolution.reserve.le))

theorem reopen_outer (i : ℕ) :
    1024 * t.reopen i ≤ t.outerRadius i :=
  (t.reopen_bound i).trans (radius_mono _ t.size.one
    (sub_le_sub (le_add_of_nonneg_right t.resolution.width.le) le_rfl))

theorem mesh_extent (i : ℕ) : t.mesh i ≤ t.extent i := by
  apply Nat.le_floor
  rw [Past.height_succ t]
  exact (period_bounds _ t.size.one
    (add_nonneg (Past.height_nonneg t i) t.resolution.width.le)).2

theorem outer_extent (i : ℕ) : t.outerRadius i ≤ t.extent i := by
  apply radius_mono _ t.size.one
  rw [Past.height_succ t]
  exact sub_le_self _ t.resolution.reserve.le

theorem extent_limit (hi : i < t.f) : 8 * t.extent i ≤ t.w := by
  have h := t.size.fits t.large (t.layer_bound _ (t.layer_mem hi)).2
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (i+1))).2
    (by norm_num : (0:ℝ) ≤ 8)) ?_
  rw [Past.height_succ t,mul_left_comm]
  exact h

include t in
theorem large_reserve : 1024 ≤ N^t.σ := by
  have hj : 1 ≤ (t.J:ℝ) := by
    exact_mod_cast t.stop.positive.trans_le t.stop.index
  refine (show (1024 : ℝ) ≤ 16464 * t.J by linarith only [hj]).trans
    (t.clearance.trans (Real.rpow_le_rpow_of_exponent_le t.size.one ?_))
  unfold σ
  linarith only [t.resolution.reserve]

theorem magnify {x y : ℝ} (h : x + t.σ ≤ y) :
    1024 * (t.r * N^x) ≤ t.r * N^y := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right t.large_reserve
    (Real.rpow_nonneg t.size.base.le _)).trans ?_
  rw [mul_comm,← Real.rpow_add t.size.base]
  exact Real.rpow_le_rpow_of_exponent_le t.size.one h

theorem old_short (hu : u < i) : t.length u ≤ t.reopen i := by
  apply Nat.floor_mono
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 1024)]
  apply t.magnify
  have h := Past.height_mono t hu
  rw [Past.height_succ t] at h
  unfold σ
  linarith only [h,t.resolution.reserve,t.resolution.narrow]

theorem extent_short (hs : step t.J ≤ margin t.α / 16384) (i : ℕ) :
    1024 * (t.extent i : ℝ) ≤ t.r * N^(t.height i + separation t.α) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (i+1))).2
    (by norm_num : (0:ℝ) ≤ 1024)) (t.magnify ?_)
  rw [Past.height_succ t]
  unfold separation σ
  linarith only [hs,t.resolution.narrow,t.resolution.width]

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open Trial.Magnetic (Entry old fresh)

variable {ν : State} {R : ℕ} {N J : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {H : Finset Trial.Magnetic.Entry → ℝ} {P : Finset Label} {D : Finset Trial.Magnetic.Entry}
    {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

def spend (U : Finset Site) (e : ℕ → ℝ) :=
  ∑ i ∈ range t.f, ((t.B U).card:ℝ) * t.survival i * e i

def failure (U : Finset Site) (G : t.Ω U → ℕ → Set (t.Stops U)) :=
  ∫ ω, ∑ i ∈ range t.f, (t.exits U).real (G ω i)ᶜ ∂(t.law U).toMeasure

theorem iterate (ω : t.Ω U) (hs : Submodular H)
    (hu : U ⊆ move c (box (2*R))) (hj : 0 ≤ J)
    (he : ∀ i < t.f, 0 ≤ e i) (hg : ∀ i < t.f, t.Adapted i (G ω i))
    (hc : ∀ i < t.f, t.Local ω i (G ω i) H (Trial.Magnetic.old P) D (e i))
    (hb : ∀ i ≤ t.f, ∀ z, t.value ω H (Trial.Magnetic.old P) D i z ∈ Set.Icc 0 J) :
    cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.old (truth (t.A U ω))) ≤
      (∫ z, cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.fresh (t.complete U ω z)) ∂t.exits U) +
      ((∑ i ∈ range t.f, (t.exits U).real (G ω i)ᶜ) + 343*N^(-epsilon t.α)) * J +
      t.spend U e := by
  have hw (n : ℕ) (hn : n ≤ t.f) : cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.old (truth (t.A U ω))) ≤
      (∫ z, t.value ω H (Trial.Magnetic.old P) D n z ∂t.exits U) +
      (∑ i ∈ range n, (t.exits U).real (G ω i)ᶜ) * J +
      ∑ i ∈ range n, ((t.B U).card:ℝ) * t.survival i * e i := by
    induction n with
    | zero => simp [value,t.stage_zero]
    | succ i ih =>
      have h := t.level ω hn (hg i hn) (he i hn) (hc i hn)
        (fun z => (hb i (Nat.le_of_succ_le hn) z).2) (fun z => (hb _ hn z).1)
      rw [sum_range_succ,sum_range_succ]
      linarith only [h,ih (Nat.le_of_succ_le hn)]
  have h := t.terminal ω hs hu hj (fun z => (hb t.f le_rfl z).2)
  unfold spend
  linarith only [h,hw t.f le_rfl]

theorem aggregate (hs : Submodular H) (hu : U ⊆ move c (box (2*R))) (hj : 0 ≤ J)
    (he : ∀ i < t.f, 0 ≤ e i) (hg : ∀ ω i, i < t.f → t.Adapted i (G ω i))
    (hc : ∀ ω i, i < t.f → t.Local ω i (G ω i) H (Trial.Magnetic.old P) D (e i))
    (hb : ∀ ω : t.Ω U, ∀ i ≤ t.f, ∀ z, t.value ω H (Trial.Magnetic.old P) D i z ∈ Set.Icc 0 J) :
    (∫ ω, cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.old (truth (t.A U ω))) ∂(t.law U).toMeasure) ≤
      (∫ ω, ∫ z, cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.fresh (t.complete U ω z))
        ∂t.exits U ∂(t.law U).toMeasure) +
      (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e := by
  have h := integral_mono (μ := (t.law U).toMeasure) Integrable.of_finite Integrable.of_finite
    (fun ω => t.iterate ω hs hu hj he (hg ω) (hc ω) (hb ω))
  rw [integral_add .of_finite .of_finite,integral_add .of_finite .of_finite,
    integral_mul_const,integral_add .of_finite .of_finite] at h
  simpa only [integral_const,probReal_univ,one_smul] using! h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
