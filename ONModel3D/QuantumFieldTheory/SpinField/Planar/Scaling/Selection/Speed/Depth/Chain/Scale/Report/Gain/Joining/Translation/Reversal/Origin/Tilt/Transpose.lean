module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Visible

/-! Take the physical alternating sum after identifying each subdomain reading, keeping one fixed test of the complete set of child words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open Reference
open Translation (Tilt)
open Recovery.Letter (Word)
open Precision.Chart (exposed)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {V X : Finset Site} {T : Tilt (Word A m)} {τ δ K : ℝ}

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem transpose {f : Finset Site → ℝ} {g : (↥V → Word A m) → ℝ} (hX : X ⊆ V)
    (hf : ∀ Y ⊆ X, f (V \ X ∪ Y) =
      read (factor T τ V) (fun x => exposed T τ V x * g x) (visible V (V \ X ∪ Y))) :
    (∑ Y ∈ X.powerset, (-1:ℝ)^(X \ Y).card * f (V \ X ∪ Y)) =
      difference (factor T τ V) (exposed T τ V) g (visible V X)ᶜ (visible V X) := by
  unfold difference
  refine sum_bij (fun Y _ => visible V Y) ?_ ?_ ?_ ?_
  · exact fun _ h => mem_powerset.mpr (visible_mono V (mem_powerset.mp h))
  · intro Y hY Z hZ he
    have hh := congrArg sites he
    rwa [sites_visible ((mem_powerset.mp hY).trans hX),
      sites_visible ((mem_powerset.mp hZ).trans hX)] at hh
  · intro U hU
    refine ⟨sites U,mem_powerset.mpr ?_,visible_sites U⟩
    exact (sites_mono (mem_powerset.mp hU)).trans (sites_visible hX).subset
  intro Y hY
  rw [hf Y (mem_powerset.mp hY),← visible_card (show X \ Y ⊆ V from sdiff_subset.trans hX)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg (fun Z : Finset (↥V) => (-1:ℝ)^Z.card) ?_
    ext i
    simp only [mem_visible,mem_sdiff]
  refine congrArg (read (factor T τ V) (fun x => exposed T τ V x * g x)) ?_
  ext i
  simp only [mem_visible,mem_union,mem_sdiff,mem_compl,i.property,true_and]

theorem transposed {f : Finset Site → ℝ} {g : (↥V → Word A m) → ℝ}
    (h : T.Disk δ K) (ht : |τ| < δ) (hX : X ⊆ V)
    (hf : ∀ Y ⊆ X, f (V \ X ∪ Y) =
      read (factor T τ V) (fun x => exposed T τ V x * g x) (visible V (V \ X ∪ Y)))
    (hg : ∀ x, |g x| ≤ 1) :
    |(∑ Y ∈ X.powerset, (-1:ℝ)^(X \ Y).card * f (V \ X ∪ Y)) / (T.partition τ).re| ≤
      (2*(K*|τ|))^X.card := by
  rw [transpose hX hf]
  simpa only [one_mul,visible_card hX] using mixed h ht (visible V X) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
