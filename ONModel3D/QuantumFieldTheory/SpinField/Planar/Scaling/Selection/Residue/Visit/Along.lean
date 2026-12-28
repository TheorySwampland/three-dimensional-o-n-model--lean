module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Operator

/-! Transfer the common operator domain and the weight restrictions
from a neighborhood in the strong table space to both trajectories.
Uniformity in time follows on the product with the interval filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Set Selection.Path
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {π : (ι → ℝ) → X}
    {l : Filter ℕ} {A : Operator E T} {k : ℕ}
    {Y : ℕ → FormalMultilinearSeries ℝ E V} {g : ℕ → FormalMultilinearSeries ℝ E E}
    {y : ℕ → ι → ℝ} {i : ℕ → ι}

theorem tendsto_axis (hy : Tendsto y l (𝓝 0)) (i : ℕ → ι) :
    Tendsto (fun p : ℕ × ℝ => axis (y p.1) (i p.1) p.2)
      (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hn := hy.norm
  rw [norm_zero] at hn
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hn.comp tendsto_fst)
  exact eventually_prod_principal_iff.mpr
    (Eventually.of_forall fun n t ht => axis_norm (y n) (i n) ht)

namespace ReferenceData

/-- The same values of the response and feedback can be read in the
weaker table norms, for all weights at once. -/
structure Compatible (S : ReferenceData X E V U T) (A : Operator E T) (z : V) : Prop where
  mem : ∀ s ∈ Ioc (0 : ℝ) 1, S.R s (S.L z) ∈ A.domain s
  table : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r,
    (S.R r).comp (S.W z) = A.response r s (S.R s (S.L z))
  last : S.D z = A.feedback (S.R 1 (S.L z))

def family (S : ReferenceData X E V U T) (π : (ι → ℝ) → X)
    (k : ℕ) (Y : ℕ → FormalMultilinearSeries ℝ E V)
    (g : ℕ → FormalMultilinearSeries ℝ E E) (y : ℕ → ι → ℝ) (i : ℕ → ι) (n : ℕ) :=
  S.flow π k (Y n) (g n) (y n) (i n)

private theorem actual_limit {a : V} {v : ℕ × ℝ → E}
    (hc : Meet.BoundedCoeff l Y) (ht : Tendsto (fun n => origin (Y n)) l (𝓝 a))
    (hv : Tendsto v (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 0)) (k : ℕ) :
    Tendsto (fun p : ℕ × ℝ => (Y p.1).partialSum (k+1) (v p))
      (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a) := by
  have hσ : Tendsto Prod.fst (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) l := tendsto_fst
  have hn := hv.norm
  rw [norm_zero] at hn
  have he := (centered_jet (bounded_reindex hc hσ) hv k).trans_tendsto hn
  have hu := (ht.comp hσ).add he
  rw [add_zero] at hu
  exact hu.congr fun p => (partialSum_split (Y p.1) k (v p)).symm

theorem along (hA : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible A z)
    (hz : ContinuousAt S.Z 0) (hπ : ContinuousAt π 0) (h₀ : π 0 = 0)
    (hc : Meet.BoundedCoeff l Y) (ht : Tendsto (fun n => origin (Y n)) l (𝓝 (S.Z 0)))
    (hy : Tendsto y l (𝓝 0)) (i : ℕ → ι) (k : ℕ) (g : ℕ → FormalMultilinearSeries ℝ E E) :
    ∀ᶠ n in l, A.Along (S.family π k Y g y i n) := by
  let u := fun p : ℕ × ℝ => axis (y p.1) (i p.1) p.2
  have hu := tendsto_axis hy i
  have hz' : ContinuousAt (S.Z ∘ π) 0 := hz.comp_of_eq hπ h₀
  have hZ : Tendsto (fun p => S.Z (π (u p))) (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (S.Z 0)) :=
    (show Tendsto (S.Z ∘ π) (𝓝 0) (𝓝 (S.Z 0)) by
      simpa only [Function.comp_apply, h₀] using hz'.tendsto).comp hu
  have hφ : ContinuousAt (S.frame π).φ 0 :=
    S.P.continuous.continuousAt.comp
      ((S.L.continuous.continuousAt.comp hz').sub continuousAt_const)
  have hv : Tendsto (fun p : ℕ × ℝ => column (S.frame π).φ (y p.1) (i p.1) p.2)
      (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 0) := by
    have he := (hφ.tendsto.comp hu).sub (hφ.tendsto.comp (hy.comp tendsto_fst))
    rw [sub_self] at he
    exact he
  have hY := actual_limit hc ht hv k
  filter_upwards [eventually_prod_principal_iff.mp ((hY.eventually hA).and (hZ.eventually hA))]
    with n hn
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht
    exact ⟨(hn t ht).1.mem s hs, (hn t ht).2.mem s hs⟩
  · intro r hr s hs t ht
    exact ⟨(hn t ht).1.table r hr s hs, (hn t ht).2.table r hr s hs⟩
  intro t ht
  exact ⟨(hn t ht).1.last, (hn t ht).2.last⟩

end ReferenceData
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
