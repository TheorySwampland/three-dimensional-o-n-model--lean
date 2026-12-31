module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Separate

/-! The connected complex corrections exactly remove the scalar gas before applying the terminal functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {a : I → ℂ} {w : I → ℝ} {rank : I → ℕ}
    {s : Finset I}

theorem deleted (h : G.Small a w s) (hr : Set.InjOn rank ↑s) (b : Finset I) :
    G.partition a (G.avoid s b) =
      G.partition a s * ∏ t ∈ G.removedSets s b, (1 + correction G rank a t) := by
  let F := value G rank a
  have ht := G.avoid_subset s b
  have he : (∑ t ∈ G.removedSets s b, difference F t) + F (G.avoid s b) = F s := by
    rw [Gas.removedSets,← difference.total F (G.avoid s b),sum_sdiff (powerset_mono.mpr ht),
      difference.total]
  have hd : Complex.exp (F (G.avoid s b)) = G.partition a (G.avoid s b) :=
    exponential (hr.mono (coe_subset.mpr ht)) (h.restrict ht)
  have hh : Complex.exp (F s) = G.partition a s := exponential hr h
  simp only [correction,add_sub_cancel,← hd,← hh]
  rw [← Complex.exp_sum,sum_neg_distrib,← Complex.exp_add,← he,add_right_comm,add_neg_cancel,
    zero_add]

theorem scalar (h : G.Small a w s) (hr : Set.InjOn rank ↑s) (b : Finset I) :
    G.partition a (G.avoid s b) = G.partition a s *
      ∑ t ∈ (G.marked s b).powerset, ∏ f ∈ t, correction G rank a f := by
  have he : (∏ t ∈ G.marked s b, (1 + correction G rank a t)) =
      ∏ t ∈ G.removedSets s b, (1 + correction G rank a t) :=
    prod_filter_of_ne fun _ ht => connected h hr ht
  rw [deleted h hr,← he,prod_one_add]

variable {A E : Type*} [CommRing A] [Algebra ℂ A] [AddCommMonoid E] [Module ℂ E]

theorem remove (h : G.Small a w s) (hr : Set.InjOn rank ↑s)
    (U : I → A) (φ : A →ₗ[ℂ] E) :
    φ (G.partition U s) = G.partition a s •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
        (∏ f ∈ q, correction G rank a f) • φ (∏ i ∈ b, (U i - algebraMap ℂ A (a i))) := by
  let v := fun i => algebraMap ℂ A (a i)
  have he (t : Finset I) : G.partition v t = algebraMap ℂ A (G.partition a t) := by
    simp only [Gas.partition,map_sum,map_prod,v]
  have hx := G.expand v (fun i => U i - v i) s
  simp only [sub_add_cancel] at hx
  rw [hx,map_sum,smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [he,scalar h hr,mul_comm,← Algebra.smul_def,map_smul,mul_smul,sum_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
