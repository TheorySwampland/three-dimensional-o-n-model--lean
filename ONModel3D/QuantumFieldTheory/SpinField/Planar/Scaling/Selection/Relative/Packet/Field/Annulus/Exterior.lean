module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder

/-! A finite magnetic record on an arbitrary region has all powers of
its linear projections in the regional product space. Exponential moments
then give density for square-integrable readings, with no disjointness
required between the component windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation

open Stress.Shear.Net.Law
open Current.Lattice.Unique (regionSpace)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe)
open scoped BoundedContinuousFunction

variable {μ : FieldLaw 2} {U : Set (Point 2)} {J : Type} [Fintype J]
    {f : J → SpinTest 2}

private def Enclosed (U : Set (Point 2)) (v : SpinTest 2) : Prop :=
  HasCompactSupport ⇑v ∧ tsupport ⇑v ⊆ U

omit [Fintype J] in
private theorem enclosed_sum (hf : ∀ i, Enclosed U (f i)) (a : J → ℝ) (s : Finset J) :
    Enclosed U (∑ i ∈ s, a i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨HasCompactSupport.zero, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨((hf i).1.smul_left (f := fun _ => a i)).add ih.1, ?_⟩
    intro y hy
    rcases tsupport_add ⇑(a i • f i) ⇑(∑ j ∈ s, a j • f j) hy with hy | hy
    · exact (hf i).2 (tsupport_smul_subset_right (fun _ => a i) ⇑(f i) hy)
    · exact ih.2 hy

private theorem projection (hf : ∀ i, Enclosed U (f i)) (L : StrongDual ℝ (J → ℝ)) :
    ∃ g : SpinTest 2, Enclosed U g ∧ ∀ ω : Field 2, L (fun i => ω (f i)) = ω g := by
  classical
  refine ⟨_, enclosed_sum hf (fun i => L (Pi.single i 1)) Finset.univ, fun ω => ?_⟩
  rw [← L.sum_comp_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (Pi.single i (ω (f i))) = ω (L (Pi.single i 1) • f i)
  have h : Pi.single i (ω (f i)) = ω (f i) • (Pi.single i 1 : J → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

private theorem localized_power (hm : HasProducts μ) {g : SpinTest 2} (hg : Enclosed U g)
    (n : ℕ) : product hm (fun _ : Fin n => g) ∈ regionSpace hm U := by
  rw [product_component]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  exact Current.Lattice.Unique.raw_mem hm
    (a := ⟨n,l,fun i => projectTest (N := 2) (l i) g⟩)
    (fun i => ⟨hasCompactSupport_projectTest hg.1 _,
      (tsupport_projectTest_subset (N := 2) (l i) g).trans hg.2⟩)

private theorem table (hm : RegularLaw μ) (hf : ∀ i, Enclosed U (f i))
    {F : (J → ℝ) → ℝ} (hF : Measurable F)
    (hP : MemLp (fun ω => F (fun i => ω (f i))) 2 μ.toMeasure) :
    hP.toLp _ ∈ regionSpace hm.products U := by
  apply (Submodule.isClosed_topologicalClosure _).closure_eq.subset
  change hP.toLp _ ∈ (regionSpace hm.products U).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [inner_toLp]
  refine integral_mul_eq_zero (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    (X := fun ω i => ω (f i)) (Measurable.of_eval fun i => (continuous_eval_const _).measurable)
    ?_ ?_ ?_ hF hP
  · intro L
    obtain ⟨g,hg,he⟩ := projection hf L
    simp_rw [he]
    exact memLp_exp hm hg.1
  · intro L n
    obtain ⟨g,_,he⟩ := projection hf L
    simp_rw [he]
    exact memLp_power hm.products g n
  · intro L n
    obtain ⟨g,hg,he⟩ := projection hf L
    simp_rw [he]
    have hp := memLp_power hm.products g n
    rw [← inner_toLp u hp, real_inner_comm]
    have heq : hp.toLp _ = product hm.products (fun _ : Fin n => g) := by
      apply Lp.ext
      filter_upwards [hp.coeFn_toLp, product_ae hm.products (fun _ : Fin n => g)] with ω h₁ h₂
      rw [h₁,h₂,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [heq]
    exact (Submodule.mem_orthogonal _ _).mp hu _
      (localized_power hm.products hg n)

private theorem supported_test (hreg : RegularLaw μ)
    {F : Thermal.Bond.Test} (hf : Cylinder U F) :
    probe μ F ∈ regionSpace hreg.products U := by
  obtain ⟨I,P,hP⟩ := hf
  let g (k : ↥I) := k.val.val
  have hi (k : ↥I) : Enclosed U (g k) :=
    k.val.property
  let X := fun ω : Field 2 => P (fun k => ω (g k))
  have hx : MemLp X 2 μ.toMeasure := by
    refine MemLp.of_bound ((P.continuous.comp (continuous_pi fun k =>
      continuous_eval_const (g k))).aestronglyMeasurable) ‖P‖ ?_
    exact .of_forall fun _ => P.norm_coe_le_norm _
  rw [show probe μ F = hx.toLp X from Lp.ext
    ((BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ F).trans
      ((EventuallyEq.of_eq hP).trans hx.coeFn_toLp.symm))]
  exact table hreg hi P.continuous.measurable hx

theorem region_ae (hreg : RegularLaw μ)
    {v : Thermal.Bond.Magnetic μ} (hv : AEStronglyMeasurable[info U] v μ.toMeasure) :
    v ∈ regionSpace hreg.products U := by
  apply (Submodule.isClosed_topologicalClosure _).closure_eq.subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate hv hε
  exact ⟨_,supported_test hreg hF,hd⟩

open Equator.Rigid (normalizedLaw)

theorem outer {Q : FieldLaw 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {f : Field 2 → ℝ}
    (s : Radial.System Q Δ) (hU : ∀ y ∈ U, r.val < Critical.Interaction.radius (y-x))
    (h : MemLp f 2 (normalizedLaw Q).toMeasure) (hv : Measurable[info U] f) :
    h.toLp f ∈ Radial.exterior s x r :=
  Current.Lattice.Unique.regionSpace_le_outer _ Δ x r hU
    (region_ae s.regular (hv.stronglyMeasurable.aestronglyMeasurable.congr h.coeFn_toLp.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
