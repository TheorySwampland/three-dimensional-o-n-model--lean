module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Outside

/-! Exterior readings of formal posterior columns pass through finite truncation in the second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory MvPowerSeries Action Action.Series
open scoped RealInnerProductSpace

variable {ι : Type*} {e : Estimates hk}

theorem word_times (S : Finset Site) (x : ↥S → A) (f g : regular hk) :
    ⟪(Hilbert.tests q).word S x,(times f g).val⟫ = ⟪cut S x f.val,g.val⟫ := by
  rw [← cut_one S x,cut_inner,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  have ha : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] Set.univ.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _)
  filter_upwards [cut_ae S x (times f g).val,cut_ae S x f.val,times_ae f g,ha]
    with z hz hn hv hu
  rw [hz,hn,hv,Pi.mul_apply,hu,Set.indicator_of_mem (Set.mem_univ _)]
  split <;> simp [mul_comm]

variable [DecidableEq ι]

def paired (S : Finset Site) (x : ↥S → A)
    (u z : (ι →₀ ℕ) → Hilbert q) (d : ι →₀ ℕ) :=
  ∑ a ∈ antidiagonal d, ⟪restrict q S x (u a.1),z a.2⟫

theorem Density.paired_report (w : Density ι e) (S : Finset Site) (x : ↥S → A)
    (z : Series ι (regular hk)) (d : ι →₀ ℕ) :
    w.report S x z d = paired S x (fun k => (w.entry k).val)
      (fun k => (Series.term k z).val) d := by
  rw [report,operate,lift_term,Submodule.coe_sum,inner_sum]
  exact sum_congr rfl fun a _ => word_times S x (w.entry a.1) (Series.term a.2 z)

omit [Fintype A] [Nonempty A] in
theorem paired_limit {σ : Type*} {l : Filter σ}
    {u z : (ι →₀ ℕ) → Hilbert q} {a h : σ → (ι →₀ ℕ) → Hilbert q}
    (hu : ∀ d, Tendsto (fun n => a n d) l (𝓝 (u d)))
    (hz : ∀ d, Tendsto (fun n => h n d) l (𝓝 (z d)))
    (S : Finset Site) (x : ↥S → A) (d : ι →₀ ℕ) :
    Tendsto (fun n => paired S x (a n) (h n) d) l (𝓝 (paired S x u z d)) :=
  tendsto_finsetSum _ fun i _ =>
    (((restrict q S x).continuous.tendsto _).comp (hu i.1)).inner (hz i.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
