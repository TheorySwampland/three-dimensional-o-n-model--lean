module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Height

/-! # Price a panel appended to an arbitrary old table

The old table is split into its true and its Gaussian entries. This is
an equality of the actual labels, including at shared sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Magnetic (Tag old fresh)
open Scale (precision)
open NonGaussian (boxSum)

variable {ν μ : Channel.State} {R : ℕ} {N K : ℝ} {U V P : Finset Site}

local notation "I" => Set.Icc (0:ℝ) 1

theorem labels_panel (D : Finset Label) (Y : Panel) :
    White.labels D.toLeft (D.toRight ∪ Y.read.toRight) = D ∪ Y.read := by
  ext i
  cases i <;> simp [White.labels,truth,Panel.read]

theorem panel_empty (μ : Channel.State) (X : ℝ) (P : Finset Site) (D : Finset Label)
    (Y : ℝ → Panel) :
    (∫ s in I, UniqueCFT.Entropy.cmi (Magnetic.H μ X) (old (truth P))
      (old (D ∪ (Y s).read)) (fresh ∅)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
  simp only [UniqueCFT.Entropy.cmi, Magnetic.fresh, Finset.image_empty, Finset.union_empty]
  ring

def panel (t : Grid ν R N) (W : Finset Site)
    (hμ : ResamplesWindow betaChi U μ) (X : ℝ)
    (hp : P ⊆ U) (D : Finset Label) (hd : sites D ⊆ U)
    (Y : ℝ → Panel) (hy : ∀ s ∈ I, (Y s).support ⊆ U) (hv : V ⊆ U)
    (hm : ∀ j : Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k)
    (hk : 0 ≤ K)
    (hc : ∀ ω : t.Ω W, ∀ b : ↥(t.B W), ∀ i : ℕ, i < t.f → (t.tag W ω b i).2.1 ⊆ V)
    (hf : ∀ L, Grid.Inside V L → IntegrableOn
      (fun s => UniqueCFT.Entropy.cmi (Magnetic.H μ X) (old (truth P))
        (old (D ∪ (Y s).read)) (fresh L)) I)
    (he : ∀ L, Grid.Inside V L → ∀ x ∈ V, IntegrableOn
      (fun s => price μ X U D.toLeft P (D.toRight ∪ (Y s).read.toRight) L x) I)
    (hb : ∀ L, Grid.Inside V L →
      (∑ x ∈ V, ∫ s in I, price μ X U D.toLeft P (D.toRight ∪ (Y s).read.toRight) L x) ≤
        K * (boxSum ν R / precision t.α ν R t.r)) :
    t.MagneticPrice W V (fun L => ∫ s in I, UniqueCFT.Entropy.cmi (Magnetic.H μ X)
      (old (truth P)) (old (D ∪ (Y s).read)) (fresh L))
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
