module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Definition

/-! # Moving exterior slots and the limit of a shell quadrature -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


abbrev Channels (α : Type) := Fin 3 → Fin 3 → α → ℝ

def sample (t : ℝ) (N : ℕ) (G : Channels Site) : Channels (Point 2) :=
  fun a b u => G a b (location t N u)

def density (A : Point 2 → Tensor) (g : Channels (Point 2)) (u : Point 2) : ℝ :=
  ∑ a, ∑ b, A u a b / 2 * g a b u

def integrate (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (g : Channels (Point 2)) : ℝ :=
  t ^ (2+k) * ∫ u in unitShell, density A g u

def quadrature (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (N : ℕ) (G : Channels Site) : ℝ :=
  t ^ (2+k) * ∑ a, ∑ b, ∑ x ∈ nodes t N, weight A t N a b x * G a b x

variable {N : ℕ}

private theorem component_integrable (hA : ContinuousOn A unitShell)
    (hc : ∀ u ∈ unitShell, location t N u ∈ nodes t N) (G : Channels Site) (a b : Fin 3) :
    Integrable (fun u => A u a b / 2 * sample t N G a b u) (volume.restrict unitShell) := by
  refine (integrable_finsetSum (nodes t N)
    (fun x _ => (cell_integrable hA t N a b x).mul_const (G a b x))).congr ?_
  filter_upwards [ae_restrict_mem compact_unitShell.measurableSet] with u hu
  rw [Finset.sum_eq_single_of_mem (location t N u) (hc u hu)]
  · simp [sample]
  intro x _ hx
  rw [ite_eq_right (Ne.symm hx), zero_mul]

theorem density_integrable (hA : ContinuousOn A unitShell)
    (hc : ∀ u ∈ unitShell, location t N u ∈ nodes t N) (G : Channels Site) :
    Integrable (density A (sample t N G)) (volume.restrict unitShell) :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    component_integrable hA hc G a b

theorem quadrature_eq (hA : ContinuousOn A unitShell)
    (hc : ∀ u ∈ unitShell, location t N u ∈ nodes t N) (G : Channels Site) :
    quadrature A k t N G = integrate A k t (sample t N G) := by
  unfold integrate density quadrature
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
    component_integrable hA hc G a b)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => component_integrable hA hc G a b)]
  exact Finset.sum_congr rfl fun b _ => weight_sum hA hc a b (G a b)

private theorem uniform_bound {G : ℕ → Point 2 → ℝ} {g : Point 2 → ℝ}
    (hm : ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop → ∀ {w : ℕ → Point 2} {u : Point 2},
      (∀ j, w j ∈ unitShell) → u ∈ unitShell → Tendsto w atTop (𝓝 u) →
        Tendsto (fun j => G (β j) (w j)) atTop (𝓝 (g u))) :
    ∃ M : ℝ, ∀ᶠ j in atTop, ∀ u ∈ unitShell, ‖G j u‖ ≤ M := by
  by_contra hb
  have hbad (l : ℕ) : ∃ j, l ≤ j ∧ ∃ u ∈ unitShell, (l : ℝ) < ‖G j u‖ := by
    by_contra! ha
    exact hb ⟨l, eventually_atTop.mpr ⟨l, ha⟩⟩
  choose β hβ w hw hs using hbad
  obtain ⟨u, hu, φ, hφ, hv⟩ := compact_unitShell.tendsto_subseq hw
  have ht := tendsto_atTop_mono hβ tendsto_id
  have h₁ := (hm (ht.comp hφ.tendsto_atTop) (fun j => hw (φ j)) hu hv).norm
  have h₂ : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨j,hj,hj'⟩ := ((h₁.eventually_lt_const (lt_add_one _)).and
    (h₂.eventually_ge_atTop (‖g u‖ + 1))).exists
  exact hj.not_ge (hj'.trans (hs (φ j)).le)

theorem quadrature_limit (hn : Tendsto n atTop atTop) (ht : 0 < t)
    (hA : ContinuousOn A unitShell) (k : ℕ) {G : ℕ → Channels Site} {g : Channels (Point 2)}
    (hm : ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop → ∀ {w : ℕ → Point 2} {u : Point 2},
      (∀ j, w j ∈ unitShell) → u ∈ unitShell → Tendsto w atTop (𝓝 u) →
      ∀ a b, Tendsto (fun j => G (β j) a b (location t (n (β j)) (w j))) atTop (𝓝 (g a b u))) :
    Tendsto (fun j => quadrature A k t (n j) (G j)) atTop (𝓝 (integrate A k t g)) := by
  let D := fun j => density A (sample t (n j) (G j))
  have hd {β : ℕ → ℕ} (hβ : Tendsto β atTop atTop) {w : ℕ → Point 2} {u : Point 2}
      (hw : ∀ j, w j ∈ unitShell) (hu : u ∈ unitShell) (hw' : Tendsto w atTop (𝓝 u)) :
      Tendsto (fun j => D (β j) (w j)) atTop (𝓝 (density A g u)) := by
    have h₀ : Tendsto w atTop (𝓝[unitShell] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw', .of_forall hw⟩
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      ((continuous_entry hA a b u hu).tendsto.comp h₀).mul (hm hβ hw hu hw' a b)
  obtain ⟨M,hM⟩ := uniform_bound (G := D) (g := density A g) hd
  have he : Tendsto (fun j => ∫ u in unitShell, D j u) atTop
      (𝓝 (∫ u in unitShell, density A g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrableOn_const compact_unitShell.measure_lt_top.ne) ?_
    · exact (covers hn ht).mono fun j hj =>
        (density_integrable hA hj (G j)).aestronglyMeasurable
    · exact hM.mono fun j hj =>
        (ae_restrict_mem compact_unitShell.measurableSet).mono hj
    · filter_upwards [ae_restrict_mem compact_unitShell.measurableSet] with u hu
      exact hd tendsto_id (fun _ => hu) hu tendsto_const_nhds
  refine (he.const_mul (t ^ (2 + k))).congr' ?_
  filter_upwards [covers hn ht] with j hj
  exact (quadrature_eq hA hj (G j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
