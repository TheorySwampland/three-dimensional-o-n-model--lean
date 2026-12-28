module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Moving offsets give local uniform convergence of any finite
polynomial in the observed moments along a single realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian Filter MeasureTheory
open FirstZero.Ball (RealWord)
open Speed (spacing)
open Equator.Orbit
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {t : ℕ → ℝ}

theorem sync_rate {X : ℕ → FieldLaw 2} (h : HasFieldLimit atTop X μ) (p : RealTest) :
    Tendsto (fun j => rate (X j) p) atTop (𝓝 (rate μ p)) :=
  (h.2 2 (fun j => componentTest 0 (![p, generator p] j))).2.2

theorem sync_variation {X : ℕ → FieldLaw 2} (h : HasFieldLimit atTop X μ) {n : ℕ}
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Tendsto (fun j => variation (X j) l f) atTop (𝓝 (variation μ l f)) :=
  tendsto_finsetSum _ fun j _ => (h.2 n (fun k =>
    componentTest (l k) (Function.update f j (generator (f j)) k))).2.2

theorem sync_response {X : ℕ → FieldLaw 2} (h : HasFieldLimit atTop X μ) (i : Separate.Test)
    (p : RealTest) : Tendsto (fun j => response i p (X j)) atTop (𝓝 (response i p μ)) :=
  (sync_variation h i.l i.f).sub (((sync_rate h p).const_mul (i.n : ℝ)).mul (Separate.sync h i))

theorem realization (hμ : μ ∈ clusterLaws ν S p) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (u j))) atTop (𝓝 μ) := by
  obtain ⟨a, ha, hl⟩ := hμ
  exact ⟨_, Speed.tendsto_neg_log ha, by simpa only [Speed.spacing_neg_log] using hl⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem continuous_word (hμ : μ ∈ clusterLaws ν S p) {n : ℕ} (l : Fin n → Fin 2)
    (f : Fin n → RealTest) : Continuous (fun d => RealWord (timeAct p d μ) l f) := by
  have hm : ∀ d, (spacing d, μ) ∈ Set.univ ×ˢ clusterLaws ν S p := fun _ => ⟨Set.mem_univ _, hμ⟩
  let F : Fin n → SpinTest 2 := fun j => componentTest (l j) (f j)
  have h := (continuousOn_mixedMoment_act hν hS hp F).comp_continuous
    (continuous_spacing.prodMk continuous_const) hm
  exact h

theorem continuous_rate (hμ : μ ∈ clusterLaws ν S p) :
    Continuous (fun d => rate (timeAct p d μ) p) :=
  continuous_word hν hS hp hμ (fun _ => 0) ![p, generator p]

theorem continuous_variation (hμ : μ ∈ clusterLaws ν S p) {n : ℕ} (l : Fin n → Fin 2)
    (f : Fin n → RealTest) : Continuous (fun d => variation (timeAct p d μ) l f) :=
  continuous_finsetSum _ fun j _ =>
    continuous_word hν hS hp hμ l (Function.update f j (generator (f j)))

theorem continuous_response (hμ : μ ∈ clusterLaws ν S p) (i : Separate.Test) :
    Continuous (fun d => response i p (timeAct p d μ)) :=
  (continuous_variation hν hS hp hμ i.l i.f).sub
    ((continuous_const.mul (continuous_rate hν hS hp hμ)).mul (continuous_word hν hS hp hμ i.l i.f))

theorem uniform_response {D : FieldLaw 2 → ℝ}
    (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hc : Continuous (fun d => D (timeAct p d μ)))
    (hD : ∀ {X : ℕ → FieldLaw 2} {P}, HasFieldLimit atTop X P →
      Tendsto (fun j => D (X j)) atTop (𝓝 (D P))) (d : ℝ) :
    TendstoUniformlyOnFilter
      (fun j u => D (law ν S (probeUnit ν S p) (spacing (t j + u))))
      (fun u => D (timeAct p u μ)) atTop (𝓝 d) := by
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  apply tendsto_of_seq_tendsto
  intro z hz
  have h := timeAct_limit hν hS hp (ht.comp hz.fst) (hY.comp hz.fst) hz.snd
  exact (((hc.tendsto d).comp hz.snd).prodMk_nhds (hD h.1)).mono_right (nhds_le_uniformity _)

theorem positive_window (ht : Tendsto t atTop atTop) (d : ℝ) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 d, 0 < probeNorm ν S p (spacing (t z.1 + z.2)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_pos hν hS hp)
  refine eventually_prod_iff.mpr ⟨_, ht.eventually (eventually_ge_atTop (b - (d - 1))),
    fun x => d - 1 < x, lt_mem_nhds (sub_lt_self _ one_pos), ?_⟩
  intro n hn x hx
  exact hb _ ((sub_le_iff_le_add.mp hn).trans (add_le_add le_rfl hx.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
