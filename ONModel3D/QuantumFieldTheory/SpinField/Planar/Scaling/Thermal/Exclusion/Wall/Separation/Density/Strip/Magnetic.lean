module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Table

/-! Removing the time masks in the magnetic (L^2) space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory Critical Critical.Interaction QFTInfra.Foundation
open Collision (HasProducts)
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within)
open Bridge.Outward (word)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {O : Set (Point 2)} {A : Block}
    {e : Fin 3} {a w : ℝ}

theorem All.eval (hm : HasProducts Q) (f : SpinTest 2) :
    All Q.toMeasure (fun ω => ω f) := by
  refine ⟨(continuous_eval_const f).measurable, fun n => ?_⟩
  simpa only [Fin.prod_const] using hm (2*n) (fun _ => f)

theorem slot_error (hA : Within O A) (n : ℕ) (i : Fin A.n) (ω : Field 2) :
    ω (A.tests i) - ω ((filtered e a w n hA).tests i) =
      ω (componentTest (A.l i)
        (A.f i - cut (period A.n) w a (phase i) e n (A.f i) (hA i).1)) := by
  rw [← map_sub]
  congr 1
  exact (map_sub (SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (A.l i) (1:ℝ) : SpinSpace 2)))
    _ _).symm

theorem magnetic_error (hm : HasProducts Q) (hk : RepresentsCompactMoments Q K)
    (hw : 0 < w) (hA : Within O A) :
    Vanishes atTop (fun _ : ℕ => Q.toMeasure)
      (fun n ω => word A ω - word (filtered e a w n hA) ω) := by
  have hμ : ∀ _ : ℕ, IsFiniteMeasure Q.toMeasure := fun _ => inferInstance
  have hb : ∃ C : ℝ, ∀ᶠ _ : ℕ in atTop, (Q.toMeasure Set.univ).toReal ≤ C :=
    ⟨1, .of_forall fun _ => by simp⟩
  convert Vanishes.finset_prod_sub hμ hb Finset.univ
    (F := fun i _ ω => ω (A.tests i))
    (G := fun i n ω => ω ((filtered e a w n hA).tests i)) ?_ ?_ using 1
  · funext n ω
    simp only [Bridge.Outward.word,Finset.prod_apply,Pi.sub_apply]
    rfl
  · intro i _
    exact ⟨fun _ => All.eval hm _, fun n => ⟨_, .of_forall fun _ => le_rfl⟩⟩
  · intro i _
    have he : (fun n => (fun ω : Field 2 => ω (A.tests i)) -
        (fun ω : Field 2 => ω ((filtered e a w n hA).tests i))) =
        fun n ω => ω (componentTest (A.l i)
          (A.f i - cut (period A.n) w a (phase i) e n (A.f i) (hA i).1)) :=
      funext fun n => funext (slot_error (e := e) (a := a) (w := w) hA n i)
    rw [he]
    exact ⟨fun _ => All.eval hm _, fun m hp =>
      moment_zero hk (show 0 < 2*m by omega) (period_pos _) hw a (phase i) e
        (A.l i) (hA i).1⟩

theorem raw_tendsto (hm : HasProducts Q) (hk : RepresentsCompactMoments Q K)
    (hw : 0 < w) (hA : Within O A) :
    Tendsto (fun n => raw hm (filtered e a w n hA)) atTop (𝓝 (raw hm A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((magnetic_error (e := e) (a := a) hm hk hw hA).limit 1 Nat.one_pos).sqrt
  simp only [Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (raw hm A) (raw hm (filtered e a w n hA)),
    Stress.Shear.Net.Law.product_ae hm A.tests,
    Stress.Shear.Net.Law.product_ae hm (filtered e a w n hA).tests] with ω hd h₁ h₂
  simpa only [Bridge.Outward.word,Pi.sub_apply,Real.inner_apply,mul_one,pow_two] using
    congrArg (fun x : ℝ => x*x) (hd.trans (congrArg₂ (· - ·) h₁ h₂)).symm

theorem raw_sum (hm : HasProducts Q) (hA : Within O A) (n : ℕ) :
    raw hm (filtered e a w n hA) = ∑ v ∈ cells A n, raw hm (cell e a w n hA v) := by
  have hcell : ∀ᵐ ω ∂Q.toMeasure, ∀ v,
      raw hm (cell e a w n hA v) ω = word (cell e a w n hA v) ω :=
    ae_all_iff.mpr fun _ => Stress.Shear.Net.Law.product_ae hm _
  apply Lp.ext
  filter_upwards [Stress.Shear.Net.Law.product_ae hm (filtered e a w n hA).tests,
    hcell, Lp.coeFn_finsetSum (cells A n) (fun v => raw hm (cell e a w n hA v))]
    with ω hω hc hs
  change raw hm (filtered e a w n hA) ω = word (filtered e a w n hA) ω at hω
  rw [hω,hs,Finset.sum_apply]
  simp_rw [hc]
  exact filtered_sum e a w n hA ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
