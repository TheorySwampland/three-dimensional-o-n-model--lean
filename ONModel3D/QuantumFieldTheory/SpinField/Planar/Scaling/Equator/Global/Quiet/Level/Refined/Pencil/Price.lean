module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two terminal comparisons bound the total information on the pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric MeasureTheory Filter
open Latitude (widths belt)
open Loop (patch)
open Bow (Listed Requires)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Pointwise ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ} {a r C l θ : ℝ} {n : ℕ}

def Priced (G : Ground H) (x : H) (a B : ℝ) :=
  ∃ g : ℝ → ℝ, IntegrableOn g widths ∧ (∫ r in widths, g r) ≤ B ∧
    ∀ᵐ r : ℝ ∂volume.restrict widths, 0 ≤ g r ∧ fee G x a r ≤ ENNReal.ofReal (g r)

def Rates (G : Ground H) (x : H) :=
  ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ), ∀ d : ℚ, (d:ℝ) ∈ Ioc 0 ε →
    Priced G x d (D * (d:ℝ) ^ (1+σ))

theorem priced (hs : Slice.Separated G x t) (ha : 0 < a)
    (he : ∀ θ ∈ belt, Shape n C l a θ) (hd : Registered t a)
    (hv : ∀ z ∈ patch, Slice.arm (Table.net G z) G.vacuum (V left a z) (V top a z) ≤
      ENNReal.ofReal (a^((5:ℝ)/4))) {B : ℝ}
    (h₁ : Bow.Bounds B (fun z => Slice.entropy G x t z (V left a z) -
      Slice.entropy G x t z (V base a z)))
    (h₂ : Bow.Bounds B (fun z => Slice.entropy G x t z (V wide a z) -
      Slice.entropy G x t z (V top a z))) :
    Priced G x a (B+B+a^((5:ℝ)/4)) := by
  have hθ : π/2 ∈ belt := ⟨by linarith,by linarith⟩
  obtain ⟨p,hp,hp',hP⟩ := h₁ _ hθ
  obtain ⟨q,hq,hq',hQ⟩ := h₂ _ hθ
  have hc : IntegrableOn (fun _ => a^((5:ℝ)/4)) widths :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine ⟨fun r => p r + q r + a^((5:ℝ)/4),(hp.add hq).add hc,?_,?_⟩
  · have hplus : IntegrableOn (fun r => p r + q r) widths := hp.add hq
    dsimp only
    rw [integral_add hplus hc,integral_add hp hq]
    refine add_le_add (add_le_add hp' hq') ?_
    rw [widths,setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  filter_upwards [hP,hQ,(he _ hθ).measured hd ha hθ hs,
    ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo)] with r hu hw hm hr
  have hz : (π/2,r) ∈ patch := ⟨hθ,hr⟩
  have hb := hv _ hz
  rw [scale _ _ hz] at hb
  have h₀ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at h₀
  have hk : (fee G x a r).toReal ≤ p r + q r + a^((5:ℝ)/4) := by
    dsimp only at hu hw hm h₀
    linarith only [(abs_le.mp hu).2,(abs_le.mp hw).1,hm.2,h₀]
  exact ⟨ENNReal.toReal_nonneg.trans hk,(ENNReal.ofReal_toReal hm.1).symm.le.trans
    (ENNReal.ofReal_le_ofReal hk)⟩

theorem Priced.mono {A B : ℝ} (ha : Priced G x a A) (hb : A ≤ B) :
    Priced G x a B := by
  obtain ⟨p,hp,hu,hv⟩ := ha
  exact ⟨p,hp,hu.trans hb,hv⟩

theorem rates (hg : Shapes) (hv : VacuumPrice G) (hs : Slice.Separated G x t)
    (he : Terminal.Estimate (Slice.entropy G x t) t) (hr : ∀ d : ℚ, Registered t d) :
    Rates G x := by
  obtain ⟨n,C,hC,l,hl,ε,hε,hg⟩ := hg
  obtain ⟨δ,hδ,hv⟩ := hv
  obtain ⟨μ,hμ,D,hD,σ,hσ,η,hη,he⟩ := he n C hC 1 one_pos
  have hz : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (hz.rpow_const_nhds_zero (sub_pos.mpr hμ.2)).eventually_le_const hl
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  change 0 < b at hb
  refine ⟨D+D+1,by positivity,min σ (1/4),by positivity,
    min ε (min δ (min η (min (b/2) 1))),by positivity,?_⟩
  intro d hd
  obtain ⟨ha,h₁,h₂,h₃,h₄,h₅⟩ : 0 < (d:ℝ) ∧ (d:ℝ) ≤ ε ∧ (d:ℝ) ≤ δ ∧
      (d:ℝ) ≤ η ∧ (d:ℝ) ≤ b/2 ∧ (d:ℝ) ≤ 1 := by
    simpa only [mem_Ioc,le_min_iff] using hd
  have hf := he _ ⟨ha,h₃⟩ l (hb' (show (d:ℝ) ∈ Ioo 0 b from
    ⟨ha,by linarith only [hb,h₄]⟩))
  have ht := hg _ ⟨ha,h₁⟩
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hr d
  refine (priced hs ha ht (hr d) (hv _ ⟨ha,h₂⟩)
    (hf _ _ ha₁ ha₂ fun _ h => (ht _ h).first)
    (hf _ _ ha₃ ha₄ fun _ h => (ht _ h).last)).mono ?_
  have hk := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha h₅
    (add_le_add (le_refl (1:ℝ)) (min_le_left σ (1/4)))) hD.le
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hk hk) (Real.rpow_le_rpow_of_exponent_ge ha h₅
    (by linarith only [min_le_right σ (1/4)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
