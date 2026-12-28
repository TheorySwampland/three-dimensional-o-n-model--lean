module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert

/-! Real cylinder restrictions in the square-integrable space of letter observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open MeasureTheory Filter Finset Meet Meet.Reading
open scoped Classical RealInnerProductSpace

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site}

def cut (S : Finset Site) (x : ↥S → A) (f : Hilbert q) : Hilbert q :=
  ((Lp.memLp f).indicator (measurable_event S x).nullMeasurableSet).toLp _

theorem cut_ae (S : Finset Site) (x : ↥S → A) (f : Hilbert q) :
    ∀ᵐ z ∂q.toMeasure, cut S x f z =
      if S.restrict (π := fun _ : Site => A) z = x then f z else 0 := by
  have he : ⇑(cut S x f) =ᵐ[q.toMeasure] (event S x).indicator f := MemLp.coeFn_toLp _
  filter_upwards [he] with z hz
  rw [hz,Set.indicator_apply]
  simp only [event,mem_cylinder,Set.mem_singleton_iff]

theorem cut_le (S : Finset Site) (x : ↥S → A) (f : Hilbert q) : ‖cut S x f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cut_ae S x f] with z hz
  rw [hz]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem cut_inner (S : Finset Site) (x : ↥S → A) (f g : Hilbert q) :
    ⟪cut S x f,g⟫ = ⟪f,cut S x g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae S x f,cut_ae S x g] with z hf hg
  rw [hf,hg]
  split <;> simp

def restrict (q : Letters A) (S : Finset Site) (x : ↥S → A) : Hilbert q →L[ℝ] Hilbert q :=
  let L : Hilbert q →ₗ[ℝ] Hilbert q :=
    { toFun := cut S x
      map_add' := by
        intro f g
        refine ext_inner_right ℝ fun h => ?_
        rw [cut_inner,inner_add_left,inner_add_left,cut_inner,cut_inner]
      map_smul' := by
        intro c f
        refine ext_inner_right ℝ fun h => ?_
        rw [cut_inner,real_inner_smul_left,real_inner_smul_left,cut_inner]
        rfl }
  L.mkContinuous 1 fun f => (cut_le S x f).trans_eq (one_mul _).symm

theorem nested (h : S ⊆ T) (x : ↥S → A) (y : ↥T → A) (f : Hilbert q) :
    cut S x (cut T y f) = if project h y = x then cut T y f else 0 := by
  apply Lp.ext
  filter_upwards [cut_ae S x (cut T y f),cut_ae T y f,Lp.coeFn_zero (μ := q.toMeasure)
    (p := 2) (E := ℝ)] with z hx hy hz
  have hp : S.restrict (π := fun _ : Site => A) z = project h (T.restrict z) := rfl
  by_cases hi : project h y = x
  · rw [ite_eq_left hi,hx,hy,hp]
    split
    · rfl
    rename_i hn
    have hn' : T.restrict (π := fun _ : Site => A) z ≠ y :=
      fun he => hn ((congrArg (project h) he).trans hi)
    rw [ite_eq_right hn']
  rw [ite_eq_right hi,hz,hx,hy,hp]
  by_cases he : T.restrict (π := fun _ : Site => A) z = y
  · rw [he,ite_eq_right hi]
    rfl
  simp [he]

variable [Fintype A]

theorem partition (S : Finset Site) (f : Hilbert q) : ∑ x, cut S x f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun x => cut S x f),
    ae_all_iff.mpr (fun x => cut_ae S x f)] with z hz he
  rw [hz]
  simp_rw [he]
  simp

theorem cut_one (S : Finset Site) (x : ↥S → A) :
    cut S x (Hilbert.tests q).one = (Hilbert.tests q).word S x := by
  have ho : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] Set.univ.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _)
  have hw : ⇑((Hilbert.tests q).word S x) =ᵐ[q.toMeasure] (event S x).indicator
      (fun _ => (1:ℝ)) := indicatorConstLp_coeFn (hs := measurable_event S x) (hμs := measure_ne_top _ _)
  apply Lp.ext
  filter_upwards [cut_ae S x (Hilbert.tests q).one,ho,hw] with z hz he hu
  rw [hz,he,hu,Set.indicator_of_mem (Set.mem_univ _),Set.indicator_apply]
  simp only [event,mem_cylinder,Set.mem_singleton_iff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
