module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Replace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information
import Mathlib.Tactic.Ring

/-! Use the actual local entropy table of the replacement algorithm
when integrating the global magnetic price. The agreement only has
to hold for heights in the unit interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Finset StatisticalMechanics MeasureTheory Scale UniqueCFT.Entropy
open Budget.Trial
open Trial.Magnetic (Tag old fresh localH)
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
    (hd : ∀ s ∈ I, sites (D s) ⊆ U) (hv : V ⊆ U) {L : Finset Tag} (hl : Inside V L)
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

theorem paid_panel (hu : W ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hB : 0 ≤ B) (he : E ≤ B / N^4) (ha : A ≤ B * (1+J)) (hc : 1 ≤ C)
    (hκ : 4*κ ≤ tolerance t.α)
    (hroom : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (hμ : ResamplesWindow betaChi U μ) (hp : P ⊆ U)
    (hd : ∀ s ∈ I, sites (D s) ⊆ U) (hv : V ⊆ U)
    (hf : ∀ L, Inside V L → IntegrableOn
      (fun s => cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) I) :
    (∫⁻ s in I, t.magnetic W μ X U P (D s)) ≤ ENNReal.ofReal (C / (N^κ)^2 * (1+J) / 4) := by
  have h := fun L hl => agreement hμ hp hd hv hl (hf L hl)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (p.paid hu hn (panel_zero μ X P D) hB (le_add_of_nonneg_right hj) he ha hc
      (magnetic_exponent hκ) hroom))
  exact p.completed_ae hu hn (volume.restrict I) (fun s L => ENNReal.ofReal
    (cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L)))
    (fun L hl => (h L hl).1) (fun L hl => (h L hl).2.1) (fun L hl => (h L hl).2.2)

theorem shell_panel (hu : W ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hm : 1 ≤ m) (hN : m ≤ N) (hj : 0 ≤ J)
    (hB : 0 ≤ B) (he : E ≤ B / N^4) (ha : A ≤ B * J) (hc : 1 ≤ C)
    (hk : 8*κ ≤ epsilon t.α) (hb : 343*B ≤ N^((1:ℝ)/2))
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (hμ : ResamplesWindow betaChi U μ) (hp : P ⊆ U)
    (hd : ∀ s ∈ I, sites (D s) ⊆ U) (hv : V ⊆ U)
    (hf : ∀ L, Inside V L → IntegrableOn
      (fun s => cmi (Magnetic.H μ X) (old (truth P)) (old (D s)) (fresh L)) I) :
    (∫⁻ s in I, t.magnetic W μ X U P (D s)) ≤
      ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal J + ENNReal.ofReal (C / m^2) := by
  have h := fun L hl => agreement hμ hp hd hv hl (hf L hl)
  exact p.shell_height hu hn hm hN hj (panel_zero μ X P D) hB he ha hc hk hb hr
    (volume.restrict I) (fun s L => ENNReal.ofReal
      (cmi (localH μ X U) (old (truth P)) (old (D s)) (fresh L)))
    (fun L hl => (h L hl).1) (fun L hl => (h L hl).2.1) (fun L hl => (h L hl).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice
