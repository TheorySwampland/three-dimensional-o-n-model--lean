module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Ward
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Representative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Converge
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PairBound

/-! A cut inequality on the finite torus, with a single injective
neighborhood of the cut. See continuity/cut.md, (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

open Critical

variable {L : Side} {r : ℕ} {i j : Fin N}

theorem periodic_cut (h : i ≠ j) (hb : 0 ≤ β)
    (hp : Set.InjOn (project L) (neighborhood (box r) : Set Site)) :
    ∀ y ∈ outside L r, (N:ℝ) * pair N β (project L) 0 y ≤
      β * Real.exp 2 * ∑ e ∈ Cut.crossing (box r),
        Cut.edgeSum (torusState N β (project L)) 0 e * edge N β L y e := by
  intro y hy
  have h0 : (0:Site) ∈ box r := by simp [box,Fintype.mem_piFinset]
  obtain ⟨b,he,hb',hi⟩ := representative h0 hp y (Finset.mem_sdiff.mp hy).2
  have hf := Cut.fourBound_of_period h hb (Charge.torus_pair_bound h hb (project L))
  have hs : IsSpinSymmetric (torusState N β (project L)) :=
    spinSymmetric_of_isotropic (rotate_torusState β (project L))
  have hu := torus_cut hf hs h (positive_torus N hb (project L)) hb h0 hb' hi
  have hx (e : LatticeBond) :
      Cut.edgeSum (torusState N β (project L)) b e = edge N β L y e := by
    rw [Cut.edgeSum, pair_eq, pair_eq, map_sub, map_sub, he, edge]
  rw [sub_zero,pair_eq,he] at hu
  simpa only [hx] using hu

theorem periodic_step (h : i ≠ j) (hb : 0 ≤ β)
    (hp : Set.InjOn (project L) (neighborhood (box r) : Set Site))
    {θ : ℝ} (ht : Cut.ratio β (torusState N β (project L)) r ≤ θ) (m : ℕ) :
    tail N β L (m+(r+1)) ≤ θ * tail N β L m :=
  (tail_step N hb L r (periodic_cut h hb hp) m).trans
    (mul_le_mul_of_nonneg_right ht (tail_nonneg N hb L m))

theorem periodic_summable_limit (h : i ≠ j) (hb : 0 < β)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun k => (a k).val) l atTop)
    (hu : Tendsto (fun k => torusState N (t k) (project (a k))) l (𝓝 μ))
    (hg : ∀ x, 0 ≤ spinTwoPoint μ x) (hs : Summable (spinTwoPoint μ)) :
    Tendsto (fun k => chi N (t k) (a k)) l (𝓝 (∑' x, spinTwoPoint μ x)) := by
  obtain ⟨r,hr⟩ := Cut.strict_ratio_of_summable hb hg hs
  obtain ⟨θ,hθ,hθ'⟩ := exists_between hr
  have hd := ((Cut.continuous_ratio N r).tendsto _).comp (ht.prodMk_nhds hu)
  refine chi_limit ha hu hs (r := r) ((Cut.ratio_nonneg hb.le hg r).trans hθ.le) hθ' ?_
  filter_upwards [ht.eventually_const_le hb, eventually_injective ha (neighborhood (box r)),
    hd.eventually_le_const hθ] with k hk hi hl
  exact ⟨hk,periodic_step h hk hi hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
