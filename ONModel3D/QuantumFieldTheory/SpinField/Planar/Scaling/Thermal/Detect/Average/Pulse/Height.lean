module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution

/-! Integrate the magnetic cost over the height of the reporting panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Magnetic (Tag old fresh)
open Scale (precision)
open NonGaussian (boxSum)

variable {ν μ : Channel.State} {R : ℕ} {N K : ℝ} {U V J P : Finset Site}

local notation "I" => Set.Icc (0:ℝ) 1

def height (t : Grid β ν R N) (W : Finset Site)
    (hμ : ResamplesWindow β U μ) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (D : ℝ → Finset White.Tag)
    (hd : ∀ s ∈ I, ∀ d ∈ D s, d.1 ∈ U) (hv : V ⊆ U)
    (hm : ∀ j : Magnetic.Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k)
    (hk : 0 ≤ K)
    (hc : ∀ ω : t.Ω W, ∀ b : ↥(t.B W), ∀ i : ℕ, i < t.f → (t.tag W ω b i).2.1 ⊆ V)
    (hf : ∀ L, Grid.Inside V L → IntegrableOn
      (fun s => UniqueCFT.Entropy.cmi (Magnetic.H μ X) (Magnetic.old (truth P))
        (Magnetic.old (White.labels J (D s))) (Magnetic.fresh L)) I)
    (he : ∀ L, Grid.Inside V L → ∀ x ∈ V,
      IntegrableOn (fun s => price β μ X U J P (D s) L x) I)
    (hb : ∀ L, Grid.Inside V L → (∑ x ∈ V, ∫ s in I, price β μ X U J P (D s) L x) ≤
      K * (NonGaussian.boxSum ν R / Scale.precision t.α ν R t.r)) :
    t.MagneticPrice W V (payment μ X J P D) (allowance t.C (order t.σ) / N^4) K where
  H L x := ∫ s in I, price β μ X U J P (D s) L x
  error := div_nonneg (allowance_nonneg t.resolution.growth.constant_pos.le _) (by positivity)
  constant := hk
  cover := hc
  nonneg _ _ _ _ := integral_nonneg fun _ => price_nonneg ..
  budget := hb
  single L hL ω b i hi hn := by
    have hs := hc ω b i hi
    have ht : Grid.Inside V (insert (t.tag W ω b i) L) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hs
      exact hL _ h
    exact accumulate (hf _ ht) (hf _ hL) (he _ hL) fun s hy =>
      single t W ω b hi hμ X hp hj (hd s hy) (fun _ h => (hL _ h).trans hv) hv hs hn hm

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Magnetic (Tag old fresh)
open Scale (precision)
open NonGaussian (boxSum)

variable {ν μ : Channel.State} {R : ℕ} {N K : ℝ} {U V P : Finset Site}

local notation "I" => Set.Icc (0:ℝ) 1

def panel (t : Grid β ν R N) (W : Finset Site)
    (hμ : ResamplesWindow β U μ) (X : ℝ)
    (hp : P ⊆ U) (D : Finset Label) (hd : sites D ⊆ U)
    (Y : ℝ → Panel) (hy : ∀ s ∈ I, (Y s).support ⊆ U) (hv : V ⊆ U)
    (hm : ∀ j : Magnetic.Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k)
    (hk : 0 ≤ K)
    (hc : ∀ ω : t.Ω W, ∀ b : ↥(t.B W), ∀ i : ℕ, i < t.f → (t.tag W ω b i).2.1 ⊆ V)
    (hf : ∀ L, Grid.Inside V L → IntegrableOn
      (fun s => UniqueCFT.Entropy.cmi (Magnetic.H μ X) (Magnetic.old (truth P))
        (Magnetic.old (D ∪ (Y s).read)) (Magnetic.fresh L)) I)
    (he : ∀ L, Grid.Inside V L → ∀ x ∈ V, IntegrableOn
      (fun s => price β μ X U D.toLeft P (D.toRight ∪ (Y s).read.toRight) L x) I)
    (hb : ∀ L, Grid.Inside V L →
      (∑ x ∈ V, ∫ s in I, price β μ X U D.toLeft P (D.toRight ∪ (Y s).read.toRight) L x) ≤
        K * (NonGaussian.boxSum ν R / Scale.precision t.α ν R t.r)) :
    t.MagneticPrice W V (fun L => ∫ s in I, UniqueCFT.Entropy.cmi (Magnetic.H μ X)
      (Magnetic.old (truth P)) (Magnetic.old (D ∪ (Y s).read)) (Magnetic.fresh L))
      (allowance t.C (order t.σ) / N^4) K := by
  have hj : D.toLeft ⊆ U :=
    fun _ h => hd (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toLeft.mp h))
  have hd' : ∀ s ∈ I, ∀ d ∈ D.toRight ∪ (Y s).read.toRight, d.1 ∈ U := by
    intro s hs d h
    rcases mem_union.mp h with h|h
    · exact hd (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp h))
    have hy' : sites (Y s).read ⊆ U := by rw [sites_read]; exact hy s hs
    exact hy' (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp h))
  have hr := height t W hμ X hp hj (fun s => D.toRight ∪ (Y s).read.toRight) hd' hv hm hk hc
    (fun L hL => by simpa only [labels_panel] using hf L hL) he hb
  unfold payment at hr
  simpa only [labels_panel] using hr

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse
end
