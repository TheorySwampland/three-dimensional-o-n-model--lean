module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Reprice

/-! Repricing an assembled graph restricted to the inner cube gives the product of its repriced slots, including non-atomic input measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Room Mass Local)
open Selection.Letter.Period.Magnetic (N)
open Selection.Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Selection.Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Selection.Letter.Period.Magnetic.Initial (product_tested Separate Tested)
open Acceleration.Menu (Size Fits changePrice retained lower_point wordGraph graph fold_apply)
open Function
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η θ : Wide} {m j n : ℕ}
    (h : Room F u η γ) (q : Room F u θ γ) (b : Size F r j n) (hw : η.val ≤ θ.val)
    {p : Flow.Pattern}

local notation "drop₀" => reprice (F := F) (le_refl u) hw

theorem clipped_product (hf : Fits F u r m j n p)
    (Y : Fin p.size → Mass F u) :
    changePrice b h hw (hf.layout.product θ q.fit.one q.upper Y) =
      hf.layout.product η h.fit.one h.upper (drop₀ ∘ Y) := by
  refine N.ext fun T => ?_
  let f := fun X => N.eval _ (changePrice b h hw
    (hf.layout.product θ q.fit.one q.upper X)) T
  let z := fun X => N.eval _ (hf.layout.product η h.fit.one h.upper (drop₀ ∘ X)) T
  have hl : Separate f := by
    intro X i
    simp only [f,changePrice,Acceleration.Menu.lower,Acceleration.Menu.clip,
      ContinuousLinearMap.comp_apply,Acceleration.Support.toSlot,Acceleration.Start.includeCell,
      Acceleration.Start.drop,N.eval_reindex,N.eval_push]
    exact product_tested _ _ _ _ X i _
  have hr : Separate z := by
    intro X i
    have he (a : Mass F u) : drop₀ ∘ update X i a = update (drop₀ ∘ X) i (drop₀ a) := by
      funext j
      by_cases e : j = i <;> simp [e]
    obtain ⟨U,hU⟩ := product_tested hf.layout η h.fit.one h.upper (drop₀ ∘ X) i T
    obtain ⟨V,hV⟩ := reprice_tested (le_refl u) hw U
    exact ⟨V,fun a => by dsimp only [z]; rw [he]; exact (hU _).trans (hV a)⟩
  refine separate_eq θ hl hr ?_ Y
  intro x
  have he : drop₀ ∘ (Slot.point θ ∘ x) = Slot.point η ∘ x :=
    funext fun i => reprice_point (le_refl u) hw (x i)
  dsimp only [f,z]
  rw [he]
  simp only [Function.comp_def]
  rw [hf.layout.product_point,hf.layout.product_point,changePrice,
    ContinuousLinearMap.comp_apply,lower_point r _ hw _ (retained b q hf x)]

theorem reprice_word (p : Flow.Pattern) (Y : Fin 2 → Mass F u) :
    changePrice b h hw (wordGraph q p r m j n Y) =
      wordGraph h p r m j n (drop₀ ∘ Y) := by
  unfold wordGraph
  split
  · rename_i hf
    exact clipped_product h q b hw hf (Y ∘ p.color)
  exact map_zero _

theorem reprice_graph [Fintype κ] (Y : Fin 2 → Mass F u) (x : κ → ℝ) :
    changePrice b h hw (graph q r m j n Y x) =
      graph h r m j n (drop₀ ∘ Y) x := by
  simp only [Acceleration.Menu.graph,fold_apply,map_sum,map_smul,reprice_word h q b hw]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
