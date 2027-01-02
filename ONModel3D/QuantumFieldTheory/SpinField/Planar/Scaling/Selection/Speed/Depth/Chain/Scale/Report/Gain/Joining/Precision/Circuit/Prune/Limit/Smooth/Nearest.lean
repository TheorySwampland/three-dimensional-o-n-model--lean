module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Margin

/-! Appending the outer variables preserves their nearest distances
up to the common margin. Their mutual collisions are left in the
original integrable density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open Finset
open QFTInfra.Foundation (Config)
open Stress.Multiple.Expansion.Window (Block)
open Chain.Scale.Report.Gain.Joining.Spherical.Pressure
open Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
open scoped Classical

variable {n : ℕ} {b : Block} {x : Config 2 n} {d α : ℝ} {y : Config 2 b.n}
    (h : Margin b x d) (hs : ∀ j, y j ∈ tsupport ⇑(b.f j))

include h hs

theorem Margin.inner_nearest (i : Fin n) :
    d ≤ nearest (Fin.append x y) (Fin.castAdd b.n i) := by
  rcases (linked (Fin.append x y) (Fin.castAdd b.n i)).2 with hu|⟨j,hj,he⟩
  · exact h.small.trans hu
  rw [he,Fin.append_left]
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact h.inner _ _ fun hij => hj (congrArg _ hij.symm)
  | right j =>
    rw [Fin.append_right]
    exact h.outer i j _ (hs j)

theorem Margin.outer_nearest (i : Fin b.n) :
    d * nearest y i ≤ nearest (Fin.append x y) (Fin.natAdd n i) := by
  have hl := mul_le_of_le_one_left (nearest_nonneg y i) h.small
  rcases (linked (Fin.append x y) (Fin.natAdd n i)).2 with hu|⟨j,hj,he⟩
  · exact hl.trans ((nearest_upper _ _).trans hu)
  rw [he,Fin.append_right]
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left,chord,dist_comm]
    exact (mul_le_of_le_one_right h.positive.le (nearest_upper y i)).trans (h.outer j i _ (hs i))
  | right j =>
    rw [Fin.append_right]
    exact hl.trans (nearest_le y (fun hij => hj (congrArg _ hij)))

theorem Margin.majorant (ha : 0 ≤ α) (hy : Function.Injective y) :
    Hard.majorant α (Fin.append x y) ≤ (d ^ (-α)) ^ (n+b.n) * Hard.majorant α y := by
  have hi := h.append hy hs
  have hn : ∀ i, 0 ≤ nearest (Fin.append x y) i ^ (-α) :=
    fun i => Real.rpow_nonneg (nearest_pos hi i).le _
  rw [Hard.majorant,Fin.prod_univ_add,pow_add,mul_assoc]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => hn _)
    (pow_nonneg (Real.rpow_nonneg h.positive.le _) _)
  · have he := prod_le_prod₀ (s := (univ : Finset (Fin n))) (fun i _ => hn (Fin.castAdd b.n i))
      (fun i _ => Real.rpow_le_rpow_of_nonpos h.positive (h.inner_nearest hs i) (neg_nonpos.mpr ha))
    simpa only [prod_const,card_univ,Fintype.card_fin] using he
  have he := prod_le_prod₀ (s := (univ : Finset (Fin b.n))) (fun i _ => hn (Fin.natAdd n i))
    (fun i _ => Real.rpow_le_rpow_of_nonpos (mul_pos h.positive (nearest_pos hy i))
      (h.outer_nearest hs i) (neg_nonpos.mpr ha))
  simpa only [Real.mul_rpow h.positive.le (nearest_nonneg y _),prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,Hard.majorant] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end
