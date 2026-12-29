module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Panel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the same completed magnetic table with an arbitrary order
of clipping. The contraction term keeps its original exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic

open Equator.Window.Ramp
open Budget.Plan (Grid)
open Budget.Plan.Grid (magneticConstant)
open Budget.Plan.Scale (epsilon)

section
open Finset StatisticalMechanics MeasureTheory Filter Budget.Plan.Scale
open Budget.Trial.Magnetic (Tag)
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site} {B m J C κ : ℝ}

include p

theorem shell_error (k : ℕ) (hu : U ⊆ move c (box (2*R))) (hm : 1 ≤ m) (hN : m ≤ N)
    (he : E ≤ B / N^(k+2)) (hb : 343*B ≤ N^((1:ℝ)/2)) :
    ((t.B U).card:ℝ) * E ≤ 1/m^k := by
  have hn := t.size.base
  have hm₀ := zero_lt_one.trans_le hm
  refine (mul_le_mul (t.size.candidates hu) he p.error (by positivity)).trans ?_
  rw [← mul_div_assoc,show 343 * N^t.δ * B = 343 * B * N^t.δ by ring]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
    (by positivity)).trans ?_
  rw [← Real.rpow_add hn]
  have h : N^((1:ℝ)/2+t.δ) ≤ N^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [t.size.upper])
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [show N^2 / N^(k+2) = 1/N^k by rw [pow_add]; field_simp]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm₀.le hN k)

theorem shell_height (k : ℕ) (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hm : 1 ≤ m) (hN : m ≤ N) (hj : 0 ≤ J) (hF : F ∅ = 0)
    (hB : 0 ≤ B) (he : E ≤ B / N^(k+2)) (ha : A ≤ B * J) (hc : 1 ≤ C)
    (hk : 8*κ ≤ epsilon t.α) (hb : 343*B ≤ N^((1:ℝ)/2))
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Tag → ℝ≥0∞) (hG : ∀ L, Grid.Inside V L → AEMeasurable (fun x => G x L) μ)
    (hp : ∀ L, Grid.Inside V L → 0 ≤ F L)
    (hg : ∀ L, Grid.Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal J + ENNReal.ofReal (C / m^k) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hc₀ := zero_lt_one.trans_le hc
  refine (p.completed_ae hu hn μ G hG hp hg).trans ?_
  rw [hF,zero_add,add_comm,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add (Grid.MagneticPrice.shell_main (t := t) hm hN hj hB ha hk hr)
    ((shell_error p k hu hm hN he hb).trans (div_le_div_of_nonneg_right hc (pow_nonneg hm₀.le _))))

end

open Finset StatisticalMechanics MeasureTheory UniqueCFT.Entropy
open Budget.Plan.Scale
open Budget.Trial
open Budget.Trial.Magnetic (Tag old fresh localH)
open NonGaussian (betaChi)
open scoped ENNReal

local notation "I" => Set.Icc (0:ℝ) 1

variable {ν μ : State} {R : ℕ} {N X : ℝ} {t : Grid ν R N} {U V W P : Finset Site}
    {D : ℝ → Finset Label} {E A B J C κ m : ℝ} {c : Site}

private theorem panel_zero (μ : State) (X : ℝ) (P : Finset Site) (D : ℝ → Finset Label) :
    (∫ s in I, cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh ∅)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
  simp only [cmi,Magnetic.fresh,image_empty,union_empty]
  ring

private theorem agreement (hμ : ResamplesWindow betaChi U μ) (hp : P ⊆ U)
    (hd : ∀ s ∈ I, sites (D s) ⊆ U) (hv : V ⊆ U) {L : Finset Tag} (hl : Grid.Inside V L)
    (hf : IntegrableOn (fun s => cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) I) :
    AEMeasurable (fun s => ENNReal.ofReal
      (cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L))) (volume.restrict I) ∧
    0 ≤ (∫ s in I, cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) ∧
    (∫⁻ s in I, ENNReal.ofReal (cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L))) ≤
      ENNReal.ofReal (∫ s in I, cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) := by
  have he : (fun s => cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L))
      =ᵐ[volume.restrict I] (fun s => cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
      (Magnetic.local_cmi μ X (Magnetic.inside_truth.mpr hp) (Magnetic.inside_old.mpr (hd s hs))
        (Magnetic.inside_fresh.mpr fun a ha => (hl a ha).trans hv)).symm
  have hi := Integrable.congr hf he
  have h (s : ℝ) : 0 ≤ cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L) :=
    (Magnetic.submodular hμ X).cmi_nonneg_of_disjoint (Magnetic.old_fresh ..)
  rw [integral_congr_ae he]
  exact ⟨hi.aemeasurable.ennreal_ofReal,integral_nonneg h,
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h)).symm.le⟩

variable (p : t.MagneticPrice W V
    (fun L => ∫ s in I, cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) E A)
include p

theorem shell_panel (k : ℕ) (hu : W ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hm : 1 ≤ m) (hN : m ≤ N) (hj : 0 ≤ J)
    (hB : 0 ≤ B) (he : E ≤ B / N^(k+2)) (ha : A ≤ B * J) (hc : 1 ≤ C)
    (hk : 8*κ ≤ epsilon t.α) (hb : 343*B ≤ N^((1:ℝ)/2))
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (hμ : ResamplesWindow betaChi U μ) (hp : P ⊆ U)
    (hd : ∀ s ∈ I, sites (D s) ⊆ U) (hv : V ⊆ U)
    (hf : ∀ L, Grid.Inside V L → IntegrableOn
      (fun s => cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) I) :
    (∫⁻ s in I, t.magnetic W μ X U P (D s)) ≤
      ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal J + ENNReal.ofReal (C / m^k) := by
  have h := fun L hl => agreement hμ hp hd hv hl (hf L hl)
  exact shell_height p k hu hn hm hN hj (panel_zero μ X P D) hB he ha hc hk hb hr
    (volume.restrict I) (fun s L => ENNReal.ofReal
      (cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L)))
    (fun L hl => (h L hl).1) (fun L hl => (h L hl).2.1) (fun L hl => (h L hl).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic
end
