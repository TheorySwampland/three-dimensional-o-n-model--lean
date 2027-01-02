module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Transpose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Presence
import Mathlib.Tactic.Positivity

/-! During the product rule some sites remain inactive even when every differentiated site is present. Their cost is paid once against the original full partition. -/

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
    {m : ℕ} {V X Y : Finset Site} {T : Tilt (Word A m)} {τ δ K : ℝ}
    {f : Finset Site → ℝ} {g : (↥V → Word A m) → ℝ}

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem partial_change (hx : X ⊆ V) (hy : Y ⊆ X)
    (hf : ∀ Z ⊆ Y, f (V \ X ∪ Z) =
      read (factor T τ V) (fun x => exposed T τ V x * g x) (visible V (V \ X ∪ Z))) :
    Switch.difference f (V \ X) Y =
      difference (factor T τ V) (exposed T τ V) g (visible V X)ᶜ (visible V Y) := by
  unfold Switch.difference difference
  refine sum_bij (fun Z _ => visible V Z) ?_ ?_ ?_ ?_
  · exact fun _ h => mem_powerset.mpr (visible_mono V (mem_powerset.mp h))
  · intro R hR S hS he
    have hh := congrArg sites he
    rwa [sites_visible ((mem_powerset.mp hR).trans (hy.trans hx)),
      sites_visible ((mem_powerset.mp hS).trans (hy.trans hx))] at hh
  · intro U hU
    refine ⟨sites U,mem_powerset.mpr ?_,visible_sites U⟩
    exact (sites_mono (mem_powerset.mp hU)).trans (sites_visible (hy.trans hx)).subset
  intro Z hZ
  rw [hf Z (mem_powerset.mp hZ),← visible_card (show Y \ Z ⊆ V from sdiff_subset.trans (hy.trans hx))]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg (fun S : Finset (↥V) => (-1:ℝ)^S.card) ?_
    ext i
    simp only [mem_visible,mem_sdiff]
  refine congrArg (read (factor T τ V) (fun x => exposed T τ V x * g x)) ?_
  ext i
  simp only [mem_visible,mem_union,mem_sdiff,mem_compl,i.property,true_and]

theorem partial_bound (h : T.Disk δ K) (ht : |τ| < δ) (hx : X ⊆ V) (hy : Y ⊆ X)
    (hf : ∀ Z ⊆ Y, f (V \ X ∪ Z) =
      read (factor T τ V) (fun x => exposed T τ V x * g x) (visible V (V \ X ∪ Z)))
    (hg : ∀ x, |g x| ≤ 1) :
    |Switch.difference f (V \ X) Y / (T.partition τ).re| ≤
      2^X.card * (K*|τ|)^Y.card := by
  have hd : Disjoint (visible V X)ᶜ (visible V Y) :=
    (disjoint_compl_left (a := visible V X)).mono_right (visible_mono V hy)
  rw [partial_change hx hy hf,difference_eq _ _ _ hd,mul_comm,← visible_card hx]
  have hk := h.price
  refine local_read h ht (visible V X) (by positivity) fun x => ?_
  rw [abs_mul,abs_prod]
  have hb := prod_le_prod₀ (s := visible V Y)
    (fun _ _ => abs_nonneg _) (fun i _ => deviation h ht i x)
  rw [prod_const,visible_card (hy.trans hx)] at hb
  exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (hg x)).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
