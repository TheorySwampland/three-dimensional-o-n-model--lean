module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Projected
import Mathlib.Tactic.Ring

/-! Recover the coarse insertion at a smaller observation radius with exponential spatial loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (canon_sum)
open Chain.Scale.Report.Gain.Carrier.Balance (partial_expand)
open Reverse (normAt lift)
open Center (observe)
open Real (exp_pos)

variable {z : Letters A} {U : Hilbert z} {δ B : ℝ}

omit [Nonempty A] in
theorem observe_tail (hz : ∀ S x, 0 < entries z S x)
    (hk : 1 ≤ k) (hd : 0 < δ) (h : Source.Bound z k δ B U) (hn : n ≤ N) :
    normAt z (2*k) (observe hz N U - lift hn (observe hz n U)) ≤
      2*Source.factor δ*B*exp (-(δ/2*(n:ℝ))) := by
  have ht := (Cell.projection_tail hz hk hd h N).reverse.chain
    (Cell.projection_tail hz hk hd h n) (by omega)
  have he : (Hilbert.tests z).expand (box N) (lift hn (observe hz n U)) =
      (Hilbert.tests z).expand (box n) (observe hz n U) :=
    ((Hilbert.tests z).expand_refine (Critical.Cut.box_subset hn) (observe hz n U)).symm
  rw [normAt,← (Hilbert.tests z).expand_sub,he,Center.observe_eq,Center.observe_eq,
    partial_expand,partial_expand,canon_sum,canon_sum]
  have hu : exp (-(δ/2*(N:ℝ))) ≤ exp (-(δ/2*(n:ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hn) (half_pos hd).le))
  refine ht.2.trans ((add_le_add (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Source.factor_pos hd).le h.nonneg)) le_rfl).trans_eq ?_)
  ring

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)

include b h in
theorem value_tail (d k : ℕ) (hk : 2 ≤ k) :
    ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i ≤ 2*R s, ∀ {n M : ℕ} (hn : n ≤ M),
        Posterior.Envelope (q s i) d (2*k) (B*discount 1 (i-R s)*exp (-(δ*n)))
          (Cell.value hκ hq (Center.corrected hκ hq F V) s x i M -
            Posterior.crop hn (Cell.value hκ hq (Center.corrected hκ hq F V) s x i n)) := by
  obtain ⟨δ,hδ,hb⟩ := Cell.spatial b h d k hk
  obtain ⟨B,hB,hb⟩ := hb 1 one_pos
  refine ⟨δ/2,half_pos hδ,2*Source.factor δ*B,
    mul_pos (mul_pos (by norm_num) (Source.factor_pos hδ)) hB,?_⟩
  filter_upwards [hb] with s he x hx i hi n M hn j hj
  simp only [Cell.value,Pi.sub_apply,Posterior.crop,Function.comp_apply,map_sub,PowerSeries.coeff_mk]
  rw [mul_assoc (2*Source.factor δ)]
  exact observe_tail _ (by omega) hδ (he x hx i hi j hj) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
