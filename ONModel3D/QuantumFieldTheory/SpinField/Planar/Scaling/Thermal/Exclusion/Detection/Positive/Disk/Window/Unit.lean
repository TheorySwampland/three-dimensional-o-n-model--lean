module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Compress

/-! The ratio of a positive trial to its projection has exact
mean one under the actual marginal of the magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

theorem integral_mean {I J : Type} [Fintype I] [Fintype J] (j : I ↪ J) (f : Test J) :
    (∫ x, mean j f x ∂prior J) = ∫ x, f x ∂prior J := by
  have he : ∀ x, mean j 1 x = 1 := by intro x; simp [mean]
  simpa only [he,mul_one,ContinuousMap.one_apply] using (mean_balance j f 1).symm

variable (g : Test (Patch n)) (hg : ∀ q, 0 < g q)

def adjust (hg : ∀ q, 0 < g q) : Test (Patch n) :=
  ⟨fun q => g q / compressed S hn g q,
    g.continuous.div (compressed S hn g).continuous
      (fun q => (compressed_positive S hn g hg q).ne')⟩

theorem adjust_mean (q : Config (Patch n)) :
    mean (coreIn S hn) (adjust S hn g hg * marginal n) q = erased S hn q := by
  let j := coreIn S hn
  let d := mean j (wave S hn*g)
  have hd : 0 < d q := mean_positive j (f := wave S hn*g)
    (fun x => mul_pos (wave_pos _ _ _) (hg x)) q
  have he : d q * (erased S hn q / d q) = erased S hn q := mul_div_cancel₀ _ hd.ne'
  refine Eq.trans ?_ he
  change _ = (∫ x, (wave S hn*g) (substitute j (q,x)) ∂prior (Core S)) * _
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let p := substitute j (q,x)
  have hw := wave_pos S hn p
  have ha : d p = d q := mean_at j _ _ _
  have hb : erased S hn p = erased S hn q := mean_at j _ _ _
  change g p / (wave S hn p * d p) * marginal n p =
    wave S hn p * g p * (erased S hn q / d q)
  rw [← wave_density S hn p,ha,hb]
  field_simp

theorem adjust_unit :
    (∫ σ, adjust S hn g hg (coord n σ) ∂vacuum) = 1 := by
  rw [law]
  change (∫ q, (adjust S hn g hg * marginal n) q ∂prior (Patch n)) = 1
  rw [← integral_mean (coreIn S hn)]
  simp only [adjust_mean]
  exact (integral_mean _ _).trans (by
    simpa only [ContinuousMap.one_apply,one_mul,integral_const,probReal_univ,
      one_smul] using (law (h := n) 1).symm)

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
