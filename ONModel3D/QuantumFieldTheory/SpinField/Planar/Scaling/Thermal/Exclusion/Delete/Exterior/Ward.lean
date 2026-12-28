module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Decay

/-! A finite sum of separated stress insertions can approximate the
special conformal derivatives on arbitrarily fine lattices. Taking
absolute values only after splitting the signed sum yields the rough
derivative bounds needed for radial inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (prediction_wall)
open Stress.Fixed.Construction.Transfer (productWord)
open Stress.Fixed.Gap
variable {k t : ℕ} {X Z : Observable} {y M : ℝ}

/-- Slots zero and one hold the central and distant observations.
All other slots are auxiliary insertions. -/
structure Word (k t : ℕ) (X Z : Observable) where
  center : Fin (k + 2) → Site
  radius : Fin (k + 2) → ℕ
  read : Fin (k + 2) → Observable
  first : center 0 = 0
  size : radius 0 = t
  near : read 0 = X
  distant : ∀ σ, read (Fin.succ (0 : Fin (k + 1))) (shift (center (Fin.succ 0)) σ) = Z σ
  finite : ∀ i, IsBoundedObservable (read i)
  localize : ∀ i, DependsOn (read i) (box (radius i) : Set Site)
  steps : ∀ i, 2 ≤ radius i
  apart : Compact.ApartAt center radius

namespace Word

variable (w : Word k t X Z)

def value : ℝ :=
  ∫ σ, X σ * Z σ * ∏ i : Fin k,
    w.read i.succ.succ (shift (w.center i.succ.succ) σ) ∂vacuum

def Controlled (M d y : ℝ) : Prop :=
  prediction (w.read (Fin.succ 0)) (w.radius (Fin.succ 0)) ≤ M * y ^ (-d) ∧
    ∀ i : Fin k, prediction (w.read i.succ.succ) (w.radius i.succ.succ) ≤ M

theorem value_eq :
    w.value = productWord (XY.freeState betaChi) w.read w.center := by
  have he (σ : SpinConfiguration 2) : shift 0 σ = σ := by funext x; simp [shift]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change X σ * Z σ * (∏ i : Fin k,
    w.read i.succ.succ (shift (w.center i.succ.succ) σ)) =
    ∏ i, w.read i (shift (w.center i) σ)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,w.near,w.first,he,w.distant,mul_assoc]

theorem price (hx : prediction X t ≤ 1) (h : w.Controlled M d y) (hm : 0 < M) (hy : 0 < y) :
    ∏ i, prediction (w.read i) (w.radius i) ≤ M * y ^ (-d) * M ^ k := by
  have hp (i) : 0 ≤ prediction (w.read i) (w.radius i) := by
    rw [prediction_wall (w.finite i).1]
    exact integral_nonneg fun _ => abs_nonneg _
  have ht : (∏ i : Fin k, prediction (w.read i.succ.succ) (w.radius i.succ.succ)) ≤ M ^ k := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun (i : Fin k) _ => hp i.succ.succ)
        (fun i _ => h.2 i))
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,w.near,w.size]
  refine (mul_le_of_le_one_left (mul_nonneg (hp _)
    (Finset.prod_nonneg fun _ _ => hp _)) hx).trans ?_
  exact mul_le_mul h.1 ht (Finset.prod_nonneg fun _ _ => hp _) (by positivity)

theorem bound (hc : Compact.ProductControl (XY.freeState betaChi) C) (hc' : 0 < C)
    (hx : prediction X t ≤ 1) (h : w.Controlled M d y) (hm : 0 < M) (hy : 0 < y) :
    |w.value| ≤ C ^ (k + 2) * (M * y ^ (-d) * M ^ k) := by
  rw [w.value_eq]
  exact (hc w.steps w.apart w.finite w.localize).trans
    (mul_le_mul_of_nonneg_left (w.price hx h hm hy) (pow_nonneg hc'.le _))

end Word

open Radial (jet)

variable {A : ι → Observable} {F : ℝ → ℝ} {a : ℝ} {n : ℕ}

theorem sum_bound (hc : Compact.ProductControl (XY.freeState betaChi) C) (hC : 0 < C)
    (hM : 0 < M) (hy : 0 < y) (hx : prediction X t ≤ 1) {q : ℕ} {b : Fin q → ℝ}
    (hb : ∑ i, |b i| ≤ M) {w : Fin q → Word k t X Z} (hw : ∀ i, (w i).Controlled M d y) :
    |∑ i, b i * (w i).value| ≤ (C * M) ^ (k + 2) * y ^ (-d) := by
  let D := C ^ (k+2) * (M * y ^ (-d) * M ^ k)
  have hp : 0 ≤ D := by unfold D; positivity
  have he : M * D = (C * M) ^ (k+2) * y ^ (-d) := by
    unfold D
    rw [mul_pow,pow_add M k 2]
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| le_trans ?_
    ((mul_le_mul_of_nonneg_right hb hp).trans_eq he)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((w i).bound hc hC hx (hw i) hM hy) (abs_nonneg _)

/-- The two distinguished slots are the original lattice test and
the rescaled distant field. Approximation of the stress integrals may
use any finite number of signed terms, with no lower mesh cutoff. -/
def Ward (l : Filter ι) (m : Filter κ) (N : ι → ℕ) (V : ℝ → κ → ι → Wall.Observable)
    (A : ι → Observable) (F : ℝ → ℝ) (s d M y : ℝ) (k : ℕ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ᶠ z in m.curry l,
    ∃ (q : ℕ) (b : Fin q → ℝ)
      (w : Fin q → Word k ⌊s * N z.2⌋₊ (A z.2) (s ^ d • ⇑(V (s * y) z.1 z.2))),
      (∑ i, |b i|) ≤ M ∧ (∀ i, (w i).Controlled M d y) ∧
      |(-1) ^ k * jet d (scaled s d F) k y - ∑ i, b i * (w i).value| < δ

theorem Ward.estimate (h : Ward l m N V A F s d M y k)
    (hc : Compact.ProductControl (XY.freeState betaChi) C) (hC : 0 < C)
    (hM : 0 < M) (hy : 0 < y) (hx : Probe l N s A) :
    |jet d (scaled s d F) k y| ≤ (C * M) ^ (k + 2) * y ^ (-d) := by
  have hn : ∀ᶠ z in m.curry l, prediction (A z.2) ⌊s * N z.2⌋₊ ≤ 1 :=
    eventually_curry_iff.mpr (.of_forall fun _ => hx.mono fun _ hj => hj.2.2)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨z,⟨q,b,w,hb,hw,he⟩,hz⟩ := ((h δ hδ).and_eventually hn).exists
  have hu := sum_bound hc hC hM hy hz hb hw
  have hv := (abs_sub_abs_le_abs_sub ((-1) ^ k * jet d (scaled s d F) k y)
    (∑ i, b i * (w i).value)).trans he.le
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hv
  linarith only [hu,hv]

theorem decay_of_ward (ht : Current.BoundedTwist) (ha : 0 < a) (ha' : a ≤ 1)
    (hm : 0 < M) (hn : d ≤ n)
    (h : ∀ s : ℝ, 0 < s → ∀ A : ι → Observable, Probe l N s A →
      ∃ F : ℝ → ℝ,
        (∀ y : ℝ, a⁻¹ * s < y → Tendsto (pairing A V y) (m.curry l) (𝓝 (F y))) ∧
        (∀ y : ℝ, a⁻¹ ≤ y → AnalyticAt ℝ (scaled s d F) y) ∧
        ∀ k : ℕ, k ≤ n + 1 → ∀ y : ℝ, a⁻¹ ≤ y → Ward l m N V A F s d M y k) :
    ∃ D > (0 : ℝ), Decay l m N V d D a⁻¹ := by
  obtain ⟨B,hB,hb⟩ := Compact.productControl free_at_chi ht
  let R := max 1 (B * M)
  have hr : 1 ≤ R := le_max_left ..
  have hR : 0 < R ^ (n + 3) := pow_pos (zero_lt_one.trans_le hr) _
  refine ⟨_,Radial.cost_pos ha hR d n,Decay.of_jet ha ha' hR hn ?_⟩
  intro s hs A hx
  obtain ⟨F,hF,hf,hw⟩ := h s hs A hx
  refine ⟨F,hF,hf,?_⟩
  intro k hk y hy
  have hp := (inv_pos.mpr ha).trans_le hy
  exact ((hw k hk y hy).estimate hb hB hm hp hx).trans
    (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (mul_pos hB hm).le (le_max_right 1 (B * M)) _).trans
        (pow_le_pow_right₀ hr (by omega))) (Real.rpow_pos_of_pos hp _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
