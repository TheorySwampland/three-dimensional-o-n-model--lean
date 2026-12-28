module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Power

/-! Identification by ordinary fixed-order magnetic moments. The
one-colour comparison uses the same geometric cuts for every moment.
Thus the source input can be given without a Fourier convergence or
exponential integrability assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus

open Filter MeasureTheory Critical
open Uniqueness (Realizes)
open NonGaussian (betaChi)
open Taylor (moment loss size)
open scoped Topology ENNReal

variable {ι : Type*} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {Q M : FieldLaw 2}
  {t C : ℝ} {j : ι → ℕ} {f : ι → Pair}

def measured (h : Realizes ν S p u Q) (j : ι → ℕ) (f : ι → Pair)
    (l : Filter ι) (M : FieldLaw 2) (g : Annulus t) : Prop :=
  ∀ k : ℕ, Integrable (fun ω : Field 2 => (ω g.val)^k) M.toMeasure ∧
    Tendsto (fun i => ∫ σ, (f i).source σ * value h (j i) g.val σ ^ k ∂vacuum)
      l (𝓝 (∫ ω, (ω g.val)^k ∂M.toMeasure))

theorem measured.as_moment {h : Realizes ν S p u Q}
    {g : Annulus t} (hm : measured h j f l M g) (k : ℕ) :
    Tendsto (fun i => moment (fieldMeasure (f i)).toMeasure (value h (j i) g.val) k) l
      (𝓝 (moment M.toMeasure (fun ω => ω g.val) k)) := by
  refine (hm k).2.congr fun i => ?_
  change _ = ∫ σ, value h (j i) g.val σ ^ k
    ∂vacuum.withDensity (ENNReal.ofReal ∘ (f i).source)
  simp only [Function.comp_def]
  rw [integral_withDensity_eq_integral_toReal_smul (f i).source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal ((f i).source_nonneg _),smul_eq_mul]

theorem measured.loss_limit [l.NeBot] {h : Realizes ν S p u Q} {g : Annulus t}
    (hm : measured h j f l M g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (hj : Tendsto j l atTop) (hC : 0 ≤ C)
    (hd : ∀ᶠ i in l, ∀ {a : Fin 2} {F : SpinConfiguration 2 → ℝ},
      Single (sites t (u (j i))) a F →
      (fieldMeasure (f i)).toMeasure.map F ≤ ENNReal.ofReal C • vacuum.map F) :
    Tendsto (loss (moment M.toMeasure (fun ω => ω g.val))) atTop (𝓝 0) := by
  have hl := (vacuum_loss h hν hS hp (twice g 0)).const_mul C
  have hr := (vacuum_loss h hν hS hp (twice g 1)).const_mul C
  have hz := hl.add hr
  rw [mul_zero,add_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => ?_) (fun n => ?_)
  · have he : Even (size n) := ⟨n+1,by unfold size Taylor.degree; omega⟩
    exact div_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun ω => he.pow_nonneg (ω g.val))) (by positivity)
  · have he : Even (size n) := ⟨n+1,by unfold size Taylor.degree; omega⟩
    have ha := fun a => ((vacuum_power h hν hS (twice g a).val (size n)).comp hj).const_mul C
    have hi := le_of_tendsto_of_tendsto (hm.as_moment (size n)) ((ha 0).add (ha 1))
      (hd.mono fun i hi => measured_power h hν hS hp ht (j i) g (f i) hC he hi)
    unfold loss
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ (2:ℝ)^size n)) (Nat.cast_nonneg (size n).factorial)).trans_eq ?_
    ring

theorem measured.exponential [l.NeBot] {h : Realizes ν S p u Q} {g : Annulus t}
    (hm : measured h j f l M g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (hj : Tendsto j l atTop) (hC : 0 ≤ C)
    (hd : ∀ᶠ i in l, ∀ {a : Fin 2} {F : SpinConfiguration 2 → ℝ},
      Single (sites t (u (j i))) a F →
      (fieldMeasure (f i)).toMeasure.map F ≤ ENNReal.ofReal C • vacuum.map F) :
    Tendsto (fun i => ∫ σ, (f i).source σ • Window.exponential g.val
      (Window.normalized h (j i) σ) ∂vacuum) l
      (𝓝 (∫ ω, Window.exponential g.val ω ∂M.toMeasure)) := by
  have hg := hm.loss_limit hν hS hp ht hj hC hd
  have ha := Taylor.characteristic_of_loss (ν := fun i => (fieldMeasure (f i)).toMeasure)
    (Z := fun i => value h (j i) g.val)
    (continuous_eval_const g.val).measurable (fun k => (hm k).1) hg
    (fun i => (continuous_value h hS _ _).measurable)
    (fun i k => ((continuous_value h hS _ _).pow k).integrable_of_hasCompactSupport
      (.of_compactSpace _)) hm.as_moment
  refine ha.congr fun i => ?_
  let F := fun σ => Window.exponential g.val (Window.normalized h (j i) σ)
  change (∫ σ, F σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal ((f i).source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f i).source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [F, ENNReal.toReal_ofReal ((f i).source_nonneg _)]

/-- The two-cut cost in one physical annulus and ordinary moments at
each fixed order imply separation. Both charged and vacuum readings
use the original probe unit. -/
theorem of_moments [l.NeBot] (h : Realizes ν S p u Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : 0 < t) (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hr : ∃ A > (0 : ℝ), ∀ᶠ i in l, ∃ r R : ℕ, 64*r ≤ R ∧
      sites t (u (j i)) ⊆ box R \ box (8*r) ∧ Exclusion.Detection.Trim.Support (f i) r R ∧
      Exclusion.Detection.Trim.cost (f i) r R ≤ A)
    (hs : (Q.toMeasure.map (read t)).MutuallySingular (M.toMeasure.map (read t)))
    (hm : ∀ g : Annulus t, measured h j f l M g) :
    ∃ I : Type, Nonempty (Phase l t (u ∘ j) f I) := by
  obtain ⟨C,hC,hd⟩ := single_eventual ℝ (N := u ∘ j) hw hr
  exact separated h hν hS hp ht hj hs fun g => (hm g).exponential hν hS hp ht hj hC.le hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
