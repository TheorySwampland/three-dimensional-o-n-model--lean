module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ReducedKernel
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfInput
import IsingI.Boundary
import IsingI.OrderedTests
import OSReconstruction.Adapter.Wightman

/-! Identify each word only in its own time order. Other chambers
use different component words. A common Euclidean shift removes the
positivity restriction on the first time without changing the gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translateTest translateTest_apply)

variable {N : ℕ+} {M : MomentFamily N}

def OrderedRecovery (D : Reduced N) (M : MomentFamily N) : Prop :=
  ∀ (k : ℕ) (l : Fin (k+1) → Fin N) (f : Test 2 (k+1)), HasCompactSupport ⇑f →
    tsupport ⇑f ⊆ orderedPositiveTimeRegion 2 (k+1) →
    M (k+1) l f = ∫ x, D.kernel (k+1) l (wickRotate x) * f x

theorem ordered_of_wick (D : Reduced N) (hw : IsJointWickPair M D.full) :
    D.OrderedRecovery M := by
  intro k l f _ hs
  obtain ⟨F,hF,_,hb,he⟩ := hw (k+1) l
  refine (he ⟨f,IsingI.vanishesOnDiagonal_of_ordered hs⟩).2.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [hx]
  have ht := IsingI.wickRotate_mem_forwardTube (hs (subset_tsupport _ hx))
  rw [IsingI.eq_of_boundary_eq hF (D.holomorphic _ _) hb (D.boundary _ _) _ ht]

theorem wick_difference (k : ℕ) (x : Config 2 (k+1)) :
    BHW.reducedDiffMap (k+1) 2 (wickRotate x) =
      fun j => wickRotatePoint (BHW.reducedDiffMapReal (k+1) 2 x j) := by
  ext i μ
  rw [BHW.reducedDiffMap_eq_successive_differences]
  change wickRotate x i.succ μ - wickRotate x i.castSucc μ =
    wickRotatePoint (x i.succ - x i.castSucc) μ
  by_cases hμ : μ = 0 <;> simp [wickRotate,wickRotatePoint,hμ,mul_sub]

theorem kernel_ordered (D : Reduced N) (k : ℕ) (l : Fin (k+1) → Fin N)
    (x : Config 2 (k+1)) (hx : x ∈ orderedPositiveTimeRegion 2 (k+1)) :
    D.kernel (k+1) l (wickRotate x) =
      (D.data k l).kernel (fun j => wickRotatePoint (BHW.reducedDiffMapReal (k+1) 2 x j)) := by
  have hz := IsingI.wickRotate_mem_forwardTube hx
  rw [tube_eq] at hz
  rw [kernel,(D.data k l).wickPairKernel_eqOn_forwardTube hz]
  exact congrArg (D.data k l).kernel (wick_difference k x)

variable {D : Reduced N}

theorem OrderedRecovery.chronological (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (k : ℕ) (l : Fin (k+1) → Fin N) (f : Test 2 (k+1)) (hc : HasCompactSupport ⇑f)
    (hs : ∀ x ∈ tsupport ⇑f, OSIIChapterV.reducedTimeProjectionCLM 2 k x ∈
      section43TimeStrictPositiveRegion k) :
    (∫ x : Config 2 (k+1),
      (D.data k l).kernel (fun j => wickRotatePoint (BHW.reducedDiffMapReal (k+1) 2 x j)) * f x)
      = M (k+1) l f := by
  obtain ⟨b,hb⟩ := hc.bddBelow_image
    (show ContinuousOn (fun x : Config 2 (k+1) => x 0 0) (tsupport ⇑f) by fun_prop)
  let a : Point 2 := Pi.single 0 (1-b)
  let v : Config 2 (k+1) := fun _ => a
  have ht (x : Config 2 (k+1)) (hx : x ∈ tsupport ⇑f) :
      x + v ∈ orderedPositiveTimeRegion 2 (k+1) := by
    have hmono : StrictMono (fun i => x i 0) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact sub_pos.mp (hs x hx i)
    have hmin : b ≤ x 0 0 := hb ⟨x,hx,rfl⟩
    intro i
    refine ⟨?_,fun j hij => add_lt_add_left (hmono hij) _⟩
    have hlo : x 0 0 ≤ x i 0 := hmono.monotone (Fin.zero_le i)
    change 0 < x i 0 + a 0
    simp only [a,Pi.single_eq_same]
    linarith
  let g := translateTest (-a) f
  let τ := Homeomorph.addRight (-v)
  have hg : ⇑g = ⇑f ∘ τ := funext (translateTest_apply _ _)
  have hc' : HasCompactSupport ⇑g := hg.symm ▸ hc.comp_homeomorph τ
  have hs' : tsupport ⇑g ⊆ orderedPositiveTimeRegion 2 (k+1) := by
    rw [hg,tsupport_comp_eq_preimage]
    intro y hy
    have hh := ht (y + -v) hy
    rwa [neg_add_cancel_right] at hh
  have ha := he k l g hc' hs'
  rw [translation_of_os hos _ l (-a) f g (translateTest_apply _ _)] at ha
  rw [ha,← integral_add_right_eq_self
    (fun x => D.kernel (k+1) l (wickRotate x) * g x) v]
  apply integral_congr_ae
  filter_upwards with x
  have hgv : g (x+v) = f x := by
    rw [hg,Function.comp_apply]
    exact congrArg f (add_neg_cancel_right x v)
  rw [hgv]
  by_cases hx : f x = 0
  · simp [hx]
  rw [D.kernel_ordered _ _ _ (ht x (subset_tsupport _ hx))]
  have hd : BHW.reducedDiffMapReal (k+1) 2 (x+v) = BHW.reducedDiffMapReal (k+1) 2 x :=
    BHW.reducedDiffMapReal_translate_uniform_eq _ _ x a
  rw [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
