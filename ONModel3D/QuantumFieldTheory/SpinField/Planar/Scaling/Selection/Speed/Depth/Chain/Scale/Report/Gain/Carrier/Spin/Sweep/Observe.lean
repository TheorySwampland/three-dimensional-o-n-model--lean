module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Window
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the two residuals on the full causal window.
The first estimate uses the coefficient sources. For the observations,
the potential and the retained layers give separate contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I]
    {σ : Type*} {F : Filter σ} {K : σ → ℕ} {q : σ → ℕ → Letters A}
    {H : ∀ s, History I (q s)} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {h : ∀ s j S x, 0 < entries (q s j) S x} {hh : ∀ s j, Homogeneous (q s j)}
    {V : σ → ℕ → ∀ l, Word A l → ℝ} {k : ℕ} {d D P r c C γ κ : ℝ} {y B : σ → ℝ}

def estimate (H : ∀ s, History I (q s)) (K : σ → ℕ) (s : σ) (z : ℤ) :=
  solve (H s).M (H s).b (z+K s).toNat

def matrix (H : ∀ s, History I (q s)) (K : σ → ℕ) (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ)
    (s : σ) := padded (K s) (H s).M M₀

omit [Fintype A] [MeasurableSingletonClass A] in
theorem estimate_eq (H : ∀ s, History I (q s)) (K : σ → ℕ)
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (s : σ) (z : ℤ) :
    residual K (matrix H K M₀) (estimate H K) s z =
      ∑ i ∈ range ((z+K s).toNat+1), (H s).b i (z+K s).toNat :=
  padded_residual K (fun s => (H s).M) M₀ (fun s => (H s).b) s z

theorem indexed {j : ℤ} {K : ℕ} (hj : j.natAbs ≤ K) :
    ((j+K).toNat:ℝ) = j+K := by
  have h : 0 ≤ j+(K:ℤ) := by omega
  exact_mod_cast Int.toNat_of_nonneg h

theorem residuals (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r)
    (hy : PositiveScale F y)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) :
    ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖residual K (matrix H K M₀) (estimate H K) s j‖ ≤
        margin D r * (y s^((3:ℝ)/2)+(y s)⁻¹*exp (-(c*(j+K s)))) := by
  filter_upwards [e,hy.pos] with s hs hy j hj
  rw [estimate_eq,← indexed hj]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i hi =>
    hs.source (j+K s).toNat (by omega) i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
    (charge_sum hD hr hy hc _))

theorem residuals_fixed (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r)
    (hc' : 0 ≤ c) (hy : PositiveScale F y) (hK : Tendsto K F atTop)
    (hy' : ∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (c*((K s:ℝ)/2)))
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (j : ℤ) :
    ∀ᶠ s in F, ‖residual K (matrix H K M₀) (estimate H K) s j‖ ≤
      2*margin D r*y s^((3:ℝ)/2) := by
  filter_upwards [e,hy.pos,hy',hK.eventually (eventually_ge_atTop (2*j.natAbs))]
    with s hs hy h₁ h₂
  rw [estimate_eq]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i hi =>
    hs.source (j+K s).toNat (by omega) i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
    (charge_right hD hr hy hc hc' h₁ _ (by omega)))

variable (J : Finset (Probe.Index A)) (O₀ : ℕ → (I → ℝ) →L[ℝ] ↥J → ℝ)

def observation (H : ∀ s, History I (q s)) (K : σ → ℕ) (h : ∀ s j S x, 0 < entries (q s j) S x)
    (hh : ∀ s j, Homogeneous (q s j)) (s : σ) :=
  padded (K s) (probes J h hh (fun s => (H s).L) s) O₀

theorem observed (hκ : 0 < κ) (hd : 0 < d) (hk : 1 ≤ k)
    (hD : 0 < D) (hP : 0 < P) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r) (hc' : 0 ≤ c)
    (hy : PositiveScale F y) (hq : ∀ s j, Lower (q s j) κ)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (a : ∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d P (B s)) :
    ∃ R > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖∑ l ∈ range (j+K s).toNat,
        observation J O₀ H K h hh s j l (estimate H K s (j-1-l))‖ ≤
        R*(1*exp (c*j.natAbs)+(y s)⁻¹*exp (-(c*(j+K s)))) := by
  obtain ⟨R,hR,hx⟩ := exposed (I := I) J hκ hd
  have hm := margin_pos hD hr.2
  refine ⟨R*(P+margin D r),by positivity,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,e,a] with s hs hs' he ha j hj
  let u := (j+K s).toNat
  have hu : u ≤ 3*K s+1 := by unfold u; omega
  have hk' : 2 ≤ 2*k := by omega
  have h₁ := hx (h s u) (hq s u) (hh s u) (n := u) (L := fun i => (H s).L i u)
    (solve (H s).M (H s).b) (W := fun i => (H s).W i u) (w := fun i => (H s).w i u)
    (G := fun i => D*r^(u-i)) (τ := fun i => charge D r (y s) i u)
    ((ha.decay u hu).mono hk' le_rfl le_rfl)
    (fun i hi x => (he.layer u hu i hi x).mono hk' le_rfl le_rfl)
    (fun i hi => (he.retained u hu i hi).1.mono hk' le_rfl le_rfl)
    (fun i hi => (he.retained u hu i hi).2)
    ((ha.shifts u hu).mono hk' le_rfl le_rfl)
  unfold observation estimate
  rw [padded_sum _ _ _ (solve (H s).M (H s).b),← indexed hj]
  refine h₁.trans ?_
  have h₂ := charge_sum hD hr hs hc u
  have h₃ : y s^((3:ℝ)/2) ≤ exp (c*j.natAbs) :=
    (Real.rpow_le_one hs.le hs' (by norm_num)).trans (Real.one_le_exp (by positivity))
  have h₄ : P ≤ P*exp (c*j.natAbs) := le_mul_of_one_le_right hP.le (Real.one_le_exp (by positivity))
  have h₅ : 0 ≤ P*((y s)⁻¹*exp (-(c*u))) := by positivity
  rw [mul_assoc R,one_mul]
  change R*(P+∑ i ∈ range (u+1), charge D r (y s) i u) ≤
    R*((P+margin D r)*(exp (c*j.natAbs)+(y s)⁻¹*exp (-(c*u))))
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h₂,h₄,h₅,mul_le_mul_of_nonneg_left h₃ hm.le]) hR.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
