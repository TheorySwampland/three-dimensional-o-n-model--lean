module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeStage
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.ChartTranslation

/-! The real trace in os/time.md uses the first point as basepoint.
A simultaneous shift, including a positive initial time, yields the
same representative on every ordered configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
open OSReconstruction OSReconstruction.OSIIChapterV Filter
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {N : ℕ+} {k r : ℕ} {C : ℝ} {d : Kernel N} {M : MomentFamily N}
  {l : Fin (k+1) → Fin N}

theorem chart_of_gaps {x : Config 2 (k+1)}
    (hx : reducedTimeProjectionCLM 2 k x ∈ section43TimeStrictPositiveRegion k) :
    x ∈ chart (k+1) := by
  have hm : StrictMono (fun j => x j 0) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact sub_pos.mp (show 0 < x i.succ 0 - x i.castSucc 0 from hx i)
  exact ⟨0,hm.injective⟩

theorem chart_section {q : Config 2 k}
    (hq : section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k) :
    diffVarSection 2 k q ∈ chart (k+1) := by
  apply chart_of_gaps
  intro i
  change 0 < diffVarSection 2 k q i.succ 0 - diffVarSection 2 k q i.castSucc 0
  rw [diffVarSection_succ,add_sub_cancel_left]
  exact hq i

theorem section_reduced (x : Config 2 (k+1)) :
    diffVarSection 2 k (BHW.reducedDiffMapReal (k+1) 2 x) = fun i => x i - x 0 := by
  ext i μ
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [diffVarSection_succ,ih]
    change x i.castSucc μ - x 0 μ + (x i.succ μ - x i.castSucc μ) = x i.succ μ - x 0 μ
    ring

theorem density_section_reduced (hd : ChartDensity M d) (ht : TranslationInvariant M)
    (l : Fin (k+1) → Fin N) {x : Config 2 (k+1)} (hx : x ∈ chart (k+1)) :
    d (k+1) l (diffVarSection 2 k (BHW.reducedDiffMapReal (k+1) 2 x)) = d (k+1) l x := by
  rw [section_reduced]
  simpa only [sub_eq_add_neg] using chart_translate hd ht l (-x 0) hx

namespace TimeKernel

def OnChart (K : TimeKernel k C r) (d : Kernel N) (l : Fin (k+1) → Fin N) : Prop :=
  ∀ τ ∈ section43TimeStrictPositiveRegion k, ∀ y : Section43SpatialSpace 2 k,
    K.complex (osiiPositiveRealTimeEmbed τ) y =
      (d (k+1) l (diffVarSection 2 k ((nPointTimeSpatialCLE 2 k).symm (τ,y))) : ℂ)

theorem onChart_of_shifted {K : TimeKernel k C r} (hd : ChartDensity M d)
    (ht : TranslationInvariant M)
    (he : ∀ τ ∈ section43TimeStrictPositiveRegion k, ∀ y : Section43SpatialSpace 2 k,
      ∃ a : Point 2, K.complex (osiiPositiveRealTimeEmbed τ) y =
        (d (k+1) l (fun i => diffVarSection 2 k ((nPointTimeSpatialCLE 2 k).symm (τ,y)) i + a) : ℂ)) :
    K.OnChart d l := by
  intro τ hτ y
  obtain ⟨a,ha⟩ := he τ hτ y
  have hs : section43QTime 2 k ((nPointTimeSpatialCLE 2 k).symm (τ,y)) ∈
      section43TimeStrictPositiveRegion k := by
    simpa only [section43QTime,ContinuousLinearEquiv.apply_symm_apply] using hτ
  rw [ha,chart_translate hd ht l a (chart_section hs)]

end TimeKernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
