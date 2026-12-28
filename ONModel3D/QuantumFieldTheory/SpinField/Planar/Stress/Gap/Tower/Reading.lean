module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Mirror

/-!
# Analytic mirror readings and their exact linearity

The parameter is the distance between the two points. The lattice
mirror is placed at the floor of half that distance in mesh units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {f g l : ℕ → Observable}

def test (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (f g : ℕ → Observable) (r : ℝ) (j : ℕ) : ℝ :=
  form ν ⌊r/2 * n j⌋₊ (f j) (g j)

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (f g : ℕ → Observable) (r : ℝ) : ℝ :=
  if 0 < r then limUnder atTop (test ν n f g r) else 0

def Regular (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (f g : ℕ → Observable) : Prop :=
  ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Set.Ioi 0) ∧
    ∀ r : ℝ, 0 < r → Tendsto (test ν n f g r) atTop (𝓝 (F r))

theorem Regular.limit (h : Regular ν n f g) (hu : 0 < u) :
    Tendsto (test ν n f g u) atTop (𝓝 (value ν n f g u)) := by
  obtain ⟨F, _, hF⟩ := h
  rw [value, ite_eq_left hu, (hF u hu).limUnder_eq]
  exact hF u hu

theorem Regular.analytic (h : Regular ν n f g) :
    AnalyticOnNhd ℝ (value ν n f g) (Set.Ioi 0) := by
  obtain ⟨F, hA, hF⟩ := h
  intro r hr
  refine (hA r hr).congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
  rw [value, ite_eq_left (show 0 < t from ht), (hF t ht).limUnder_eq]

theorem Regular.comm (h : Regular ν n f g) (hν : IsFreeBoundaryState betaChi ν)
    (hf : ∀ j, IsBoundedObservable (f j)) (hg : ∀ j, IsBoundedObservable (g j)) :
    Regular ν n g f := by
  refine ⟨_, h.analytic, fun r hr => (h.limit hr).congr fun j => ?_⟩
  exact form_comm hν _ (hf j) (hg j)

theorem Regular.add (h : Regular ν n f g) (h' : Regular ν n l g)
    (hf : ∀ j, IsBoundedObservable (f j)) (hl : ∀ j, IsBoundedObservable (l j))
    (hg : ∀ j, IsBoundedObservable (g j)) : Regular ν n (f + l) g := by
  refine ⟨_, h.analytic.add h'.analytic,
    fun r hr => ((h.limit hr).add (h'.limit hr)).congr fun j => ?_⟩
  exact (form_add ν _ (hf j) (hl j) (hg j)).symm

theorem Regular.smul (h : Regular ν n f g) (b : ℝ) : Regular ν n (b • f) g := by
  refine ⟨fun r => b * value ν n f g r, analyticOnNhd_const.mul h.analytic,
    fun r hr => ((h.limit hr).const_mul b).congr fun j => ?_⟩
  exact (form_smul ν _ _ _ b).symm

theorem regular_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (g : ℕ → Observable) : Regular ν n 0 g := by
  refine ⟨fun _ => 0, analyticOnNhd_const, fun _ _ => tendsto_const_nhds.congr fun j => ?_⟩
  simp [test, form]

/-- Analyticity of two chosen source labels along the positive axis. -/
theorem regular_joint {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    (hh : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (i j : ι) (hU : (Y i).X = U.X) (hV : (Y j).X = (reflected V).X) :
    Regular ν n U.X V.X := by
  let q : Config 2 2 := ![0, axis (d := 2) 2]
  have he (r : ℝ) : r • q = ![0, PointSource.image (r/2)] := by
    funext l
    rw [PointSource.image, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    fin_cases l
    · exact smul_zero r
    · rfl
  refine ⟨fun r => H 2 ![i,j] (r • q), ?_, fun r hr => ?_⟩
  · intro r hr
    have h : Function.Injective (r • q) := by
      rw [he r]
      exact PointSource.image_distinct (half_pos hr)
    have hq : AnalyticAt ℝ (fun t : ℝ => t • q) r := analyticAt_id.smul analyticAt_const
    exact (hh.analytic ![i,j] h).comp (f := fun t : ℝ => t • q) hq
  have hm := hh.mirror i j hn (half_pos hr)
  change Tendsto _ _ (𝓝 (H 2 ![i,j] (r • q)))
  rw [he r]
  rw [hU, hV] at hm
  exact hm.congr fun k => (form_mixed ν _ (U.X k) (V.X k)).symm

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
