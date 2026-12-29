module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Window

/-! Each outer window and incoming probe may use its own compact
support. Their coordinate projections fit in one radial observation domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Critical.Interaction
open Thermal.Dose.Leg (Magnetic)
open Thermal.Dose.Neutral.Dipole (vacuum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {n m : ℕ}
    {ι : Type*} {l : Filter ι} {A : Data ι} {x : Magnetic K Δ}

def punctured : Set (Point 2) := {z | z ≠ 0 ∧ QFTInfra.Foundation.radius z < 1}

theorem punctured_open : IsOpen punctured :=
  (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_lt Stress.Geometry.continuous_radius continuous_const)

structure WindowWeight (w : Config 2 n → ℝ) : Prop where
  continuous : Continuous w
  compact : HasCompactSupport w
  points : ∀ u ∈ tsupport w, ∀ j, u j ∈ punctured

private theorem bound_of_compact {w : Config 2 n → ℝ} (h : WindowWeight w) :
    ∃ M ≥ (0:ℝ), ∀ u, |w u| ≤ M := by
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ tsupport w
  · exact (by simpa only [Real.norm_eq_abs] using hM z hz : |w z| ≤ M).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
  exact le_max_right _ _

theorem Source.panel [l.NeBot] (h : Source l A x)
    (p p' : Fin n → Bool) (q : Fin m → Bool)
    {w : Config 2 n → ℝ} {v : Config 2 m → ℝ}
    (hw : WindowWeight w) (hv : WindowWeight v) :
    Report l (volume : Measure (Config 2 n × Config 2 m))
      (fun i uz => (w uz.1 * v uz.2) * A.pair i
        (Lattice.tensor ((A.probe i).mode p uz.1) ((A.probe i).mode p' uz.1) *
          cut ((A.probe i).mode q uz.2)))
      (fun uz => (w uz.1 * v uz.2) *
        ⟪Double.wedge (vacuum K Δ) x,alternate K Δ p p' q uz.1 uz.2⟫_ℝ) := by
  let S (k : ℕ) (a : Config 2 k → ℝ) := ⋃ j : Fin k, (fun z : Config 2 k => z j) '' tsupport a
  have hc {k : ℕ} {a : Config 2 k → ℝ} (ha : WindowWeight a) : IsCompact (S k a) :=
    isCompact_iUnion fun j => ha.compact.image (continuous_apply j)
  have hs {k : ℕ} {a : Config 2 k → ℝ} (ha : WindowWeight a) : S k a ⊆ punctured := by
    rintro y hy
    obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
    exact ha.points z hz j
  obtain ⟨D,hD,hint,hU⟩ := exists_compact_between ((hc hw).union (hc hv)) punctured_open
    (Set.union_subset (hs hw) (hs hv))
  let front (uz : Config 2 (n+m)) : Config 2 n := fun j => uz (Fin.castAdd m j)
  let rear (uz : Config 2 (n+m)) : Config 2 m := fun j => uz (Fin.natAdd n j)
  have hf : Continuous front := continuous_pi fun j => continuous_apply (Fin.castAdd m j)
  have hr : Continuous rear := continuous_pi fun j => continuous_apply (Fin.natAdd n j)
  have hcont : Continuous (fun uz => w (front uz) * v (rear uz)) :=
    (hw.continuous.comp hf).mul (hv.continuous.comp hr)
  obtain ⟨M,hM₀,hM⟩ := bound_of_compact hw
  obtain ⟨N,_,hN⟩ := bound_of_compact hv
  have hb (uz : Config 2 (n+m)) : |w (front uz) * v (rear uz)| ≤ M*N := by
    rw [abs_mul]
    exact mul_le_mul (hM _) (hN _) (abs_nonneg _) hM₀
  have hzero (uz : Config 2 (n+m)) (hz : ∃ j, uz j ∉ interior D) :
      w (front uz) * v (rear uz) = 0 := by
    obtain ⟨j,hj⟩ := hz
    cases j using Fin.addCases with
    | left j =>
      apply mul_eq_zero.mpr
      left
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hj (hint (Or.inl (Set.mem_iUnion.mpr ⟨j,front uz,h,rfl⟩)))
    | right j =>
      apply mul_eq_zero.mpr
      right
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hj (hint (Or.inr (Set.mem_iUnion.mpr ⟨j,rear uz,h,rfl⟩)))
  apply (h.alternate_report hD (fun z hz => hU hz) p p' q hcont.measurable hcont.continuousOn hb
    hzero).append.congr <;> intros <;> simp only [front,rear,Fin.append_left,Fin.append_right]

theorem Report.reindex {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : ι → Y → ℝ} {f : Y → ℝ}
    (h : Report l ν F f) {p : X → Y} (hp : MeasurePreserving p μ ν) (he : MeasurableEmbedding p) :
    Report l μ (fun i z => F i (p z)) (fun z => f (p z)) :=
  ⟨(hp.integrable_comp_emb he).mpr h.integrable,
    h.eventual.mono fun _ hi => (hp.integrable_comp_emb he).mpr hi,
    by simpa only [← hp.integral_comp he] using h.limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
