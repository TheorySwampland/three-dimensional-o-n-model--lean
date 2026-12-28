module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Kernel

/-! Use the actual spin reflection to eliminate the second magnetic
coordinate. The conclusion holds on the closed span of all odd
words invariant under reflection of the second color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open NonGaussian (betaChi)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {μ : Spectrum}

def realWord (a : Word) : Prop :=
  _root_.Odd a.length ∧ ∏ i, Color.coeff ![true,false] (a.label i) = 1

def realSpan (K : Kernel 2) (Δ : ℝ) : Submodule ℝ (Magnetic K Δ) :=
  (Submodule.span ℝ (Set.range (fun a : {a : Word // realWord a} =>
    vector (magneticExtension K) Δ a.val))).topologicalClosure

theorem read_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (d : Bond.Radial Q Δ μ)
    {a : Word} (ha : realWord a) : Layer.readZero d.K a 1 = 0 := by
  obtain ⟨_,_,hr,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  let l := Fin.append a.label (fun _ : Fin 1 => (1:Fin 2))
  let x := Fin.append a.outer (fun _ : Fin 1 => (0:Point 2))
  have hx : Function.Injective x :=
    Fin.append_injective_iff.mpr ⟨a.outer_distinct,fun _ _ _ => Subsingleton.elim _ _,
      fun j _ => inv_ne (a.nonzero j)⟩
  have ht := Color.kernel (Equator.Rigid.cluster_orthogonal hν hS hQ) hr.1 hk
    (Equiv.refl _) ![true,false] l x hx
  have he : (∏ i, Color.coeff ![true,false] (l i)) = -1 := by
    rw [Fin.prod_univ_add]
    simp only [l,Fin.append_left,Fin.append_right,ha.2,Fin.prod_univ_one,one_mul]
    norm_num [Color.coeff,direction]
  rw [he,neg_one_mul] at ht
  have hz : Equator.Magnetic.kernel Q _ l x = 0 := neg_eq_self.mp ht.symm
  rw [d.probe_kernel l hx] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_pos d.unit.property _).ne'

theorem real_sector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (d : Bond.Radial Q Δ μ)
    (hg : Geometry d.K Δ) (hh : Full d.K Δ) :
    realSpan d.K Δ ≤ sector Δ (Magnet.state d.K Δ 0) := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) sector_closed
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  refine hg.odd_sector hh (word_odd _ _ ha.1) ?_
  have ht := (tendsto_const_nhds (x := vector (magneticExtension d.K) Δ a)).inner
    (𝕜 := ℝ) (hg.limit 1)
  have he := tendsto_nhds_unique ht (hg.read 1 a)
  rw [read_zero hν hS hf hQ d ha,mul_zero] at he
  exact he

theorem real_center (hg : Geometry K Δ) :
    Magnet.state K Δ 0 ∈ realSpan K Δ := by
  have h0 : realWord (Magnet.leg 0) := by
    constructor
    · exact ⟨0,rfl⟩
    change (∏ _ : Fin 1, Color.coeff ![true,false] 0) = 1
    norm_num [Color.coeff,direction]
  refine Submodule.isClosed_topologicalClosure _ |>.mem_of_tendsto (hg.limit 0) ?_
  filter_upwards [Layer.eventually_unit] with t ht
  unfold Magnet.approach Magnet.base Layer.normalized
  rw [smul_apply,flow_vector hg.conformal hg.bounded ht,orbit,scaled,state,
    dite_eq_left ((Magnet.leg 0).good.shrink ht.1 ht.2)]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨⟨ht.word (Magnet.leg 0),h0⟩,rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
