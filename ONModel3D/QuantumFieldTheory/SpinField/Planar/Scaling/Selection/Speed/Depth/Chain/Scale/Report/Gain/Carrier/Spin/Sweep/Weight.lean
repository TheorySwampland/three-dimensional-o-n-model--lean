module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Trend
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On any subinterval the exponential coefficient estimate
controls a single representative modulo translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed Represented)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I]
    {σ : Type*} {F : Filter σ} {K : σ → ℕ} {q : σ → ℕ → Letters A}
    {H : ∀ s, History I (q s)} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {h : ∀ s j S x, 0 < entries (q s j) S x} {hh : ∀ s j, Homogeneous (q s j)}
    {V : σ → ℕ → ∀ l, Word A l → ℝ} {k : ℕ} {d D P r c C γ κ : ℝ} {y B : σ → ℝ}


variable {p : Letters A} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p}

theorem larger {u : ℕ → Letters A} {v : ℕ → ∀ l, Word A l → ℝ}
    {hu : ∀ j, Homogeneous (u j)} {t m : ℕ} {S T γ' : ℝ}
    (h : Represented hu k m d D t γ S v) (hT : 0 ≤ T) (hs : S ≤ T) (hg : γ ≤ γ') :
    Represented hu k m d D t γ' T v := by
  intro i hi
  obtain ⟨hf,w,hw,hm,he⟩ := h i hi
  exact ⟨hf,w,hw,hm,fun M => (he M).trans (mul_le_mul hs
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)))
    (Real.exp_pos _).le hT)⟩

theorem coefficient_power (R : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ a : ℕ, ∀ {σ : Type*} {F : Filter σ} {y : σ → ℝ}, PositiveScale F y →
    ∀ P ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 2*depth y R s,
      P*exp (γ*((j:ℤ)-depth y R s).natAbs) ≤ y s^(-(a:ℝ)) := by
  obtain ⟨a,ha⟩ := power_price R (exp γ) (Real.one_le_exp hγ)
  refine ⟨a,?_⟩
  intro σ F y hy P hP
  filter_upwards [ha hy P hP] with s hs j hj
  refine le_trans ?_ hs
  rw [← Real.exp_natCast_mul,mul_comm γ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ)) hP

theorem local_representatives {x : σ → ℝ} {a : ℕ}
    (hy : PositiveScale F y) (hx : ∀ᶠ s in F, 0 ≤ x s ∧ x s ≤ 1)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r) (hγ : 0 < γ) (hγ' : γ < c)
    (hd : 0 < d) (hD : 0 < D) (hk : 1 ≤ k)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (u : ∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d P (B s))
    (hu : ∀ᶠ s in F, P ≤ y s^(-(a:ℝ)) ∧ B s ≤ y s^(-(a:ℝ)))
    (hg : ∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (γ/2*((K s:ℝ)/2)))
    (hA : ∀ A ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 2*K s,
      A*exp (γ*((j:ℤ)-K s).natAbs) ≤ y s^(-(a:ℝ)))
    (hC : 0 < C)
    (hb : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖estimate H K s j‖ ≤ C*(x s+y s^((3:ℝ)/2))*exp (γ*j.natAbs)) :
    ∃ C₀ > (0:ℝ), ∀ᶠ s in F, ∀ j t : ℕ, j+t ≤ 2*K s+1 →
      Represented (q := fun i => q s (j+i)) (fun i => hh s (j+i)) k 27 d (y s^(-(a:ℝ))) t γ
        (C₀*exp (γ*((j:ℤ)-K s).natAbs)*(x s+y s^((3:ℝ)/2))) (fun i => V s (j+i)) := by
  obtain ⟨A,hA₀,hrp⟩ := Couple.represented (I := I) hγ.le hγ' hD.le hd le_rfl
  have hm := margin_pos hD hr.2
  let C₀ := A*(C+2*margin D r)
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hx,e,u,hu,hg,hb,
    hA (2*C₀) (by positivity),columns hr hc hD e]
    with s hs hs' hx he hu hcap hshield hb hpow hl
  let ρ := y s^((3:ℝ)/2)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hs _
  have hρ' : ρ ≤ 1 := Real.rpow_le_one hs.le hs' (by norm_num)
  let S := C*(x s+ρ)
  let T := 2*margin D r*ρ
  have hx₀ := hx.1
  have hS : 0 ≤ S := by unfold S; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hST : A*(S+T) ≤ C₀*(x s+ρ) := by
    unfold S T C₀
    linarith only [mul_nonneg hA₀.le (mul_nonneg hm.le hx₀)]
  have hST' : A*(S+T) ≤ 2*C₀ := by
    linarith only [hST,mul_le_mul_of_nonneg_left hx.2 hC₀.le,mul_le_mul_of_nonneg_left hρ' hC₀.le]
  have hrep := hrp (hh s) (k := k) (n := 2*K s) (D := y s^(-(a:ℝ))) (o := K s)
    (M := (H s).M) (L := (H s).L) (b := (H s).b) (W := (H s).W)
    (v := V s) (g := fun i j z => canon (h s j) ((H s).L i j (Pi.single z 1)))
    (w := (H s).w) (τ := charge D r (y s)) hk hS hT
    (fun j hj => (hu.decay j (by omega)).mono le_rfl le_rfl hcap.1)
    (fun j hj i hi z => hl j (by omega) i hi z)
    (fun j hj i hi z => summed_canon (h s j) hk hd (hl j (by omega) i hi z))
    (fun j hj i hi => (he.retained j (by omega) i hi).1)
    (fun j hj i hi => (he.retained j (by omega) i hi).2)
    (fun j _ => charge_bound hD hr hs hs' ((half_lt_self hγ).le.trans (hγ'.le.trans hc))
      (half_pos hγ).le (half_lt_self hγ).le hshield j)
    (fun j hj => by
      have ha := hb ((j:ℤ)-K s) (by omega)
      rwa [estimate,sub_add_cancel,Int.toNat_natCast] at ha)
    (fun j hj => (hu.shifts j (by omega)).mono le_rfl le_rfl hcap.2)
    (fun j hj => (mul_le_mul_of_nonneg_right hST' (Real.exp_pos _).le).trans (hpow j hj))
  intro j t hj
  refine larger (hrep j t hj) (by positivity) ?_ le_rfl
  exact (mul_le_mul_of_nonneg_right hST (Real.exp_pos _).le).trans_eq (by unfold ρ; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
