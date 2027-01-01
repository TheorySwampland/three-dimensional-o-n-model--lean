module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Bound

/-! Realize a shifted partial primitive as the precise finite input of the doubled panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H V : Layers A}


theorem crop_eq (hh : Homogeneous q) (u : Site) (i : ↥(box m))
    (h : τ u (box s) ⊆ box (2*s)) (V : Layers A) :
    (Hilbert.tests q).expand (box (combine (2*s) m))
      (stem {i} V s ∘ crop (block_place h m)) =
    translate hh (width m • u + i.val) ((Hilbert.tests q).expand (box s) (partialWord V s)) := by
  rw [expand_crop hh (block_place h m), translate_apply_add]
  have he : stem {i} V s = partialWord V s ∘ crop (move_inside i.property (child_room m s)) := by
    funext x
    simp only [stem,sum_singleton,Function.comp_apply]
  rw [he,expand_crop hh (move_inside i.property (child_room m s))]

variable [Nonempty A]

include hz in
theorem estimate (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 2 ≤ k) (hd : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H)
    (hv : Decays q (input d k) δ D V) (hh' : Homogeneous z)
    (u : ↥(box 1)) (i : ↥(box m)) (h : τ u.val (box s) ⊆ box (2*s))
    (he : Moment (table z hz (box (2*s))) k (exp (-(ρ*s)))
      (fun x => vary hc hq (2*s) d (fun _ => H)
        (stem {i} V s ∘ crop (block_place h m)) x - sample hc hq d H i V s (crop h x))) :
    ‖evaluate hc hq z (2*s) d H (translate hh (width m • u.val + i.val) (summed q V)) -
      translate hh' u.val ((Hilbert.tests z).expand (box s) (sample hc hq d H i V s))‖ ≤
        rough m d (2*s) D*(D*exp (-(δ*((s+1:ℕ):ℝ)))) + exp (-(ρ*s)) := by
  have hi := (input_two d (by omega : 0 < k)).trans (input_le d k)
  have ht := (layers_tail hi hd hv (s+1)).shift hh (width m • u.val + i.val)
  rw [← partial_expand,map_sub,← crop_eq hh u.val i h] at ht
  have h₁ := bound hc hq hz hh hp hk hd hD hf ht (2*s)
  rw [map_sub,evaluate_expand] at h₁
  have h₂ := norm hk (he.expand (by omega))
  change ‖(Hilbert.tests z).expand (box (2*s))
    (vary hc hq (2*s) d (fun _ => H) (stem {i} V s ∘ crop (block_place h m)) -
      sample hc hq d H i V s ∘ crop h)‖ ≤ exp (-(ρ*s)) at h₂
  rw [← (Hilbert.tests z).expand_sub] at h₂
  rw [← expand_crop hh' h]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
