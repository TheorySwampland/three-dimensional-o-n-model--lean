module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Return

/-! One asymmetric lattice comparison with nested tail quantifiers.
After the first mesh is fixed, the second mesh can be chosen as fine
as needed for that particular first mesh and configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open Reflect (Along Often positive axisIndex sites sites_along index channel normalized
  realization injective near visit_limit visits_ne discrepancy)
open Fuse (Patch)
open UniqueCFT.Kelvin (positions)
open FirstZero.Ball (Away)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2} {η : ℝ}
    {m : ℕ} {x : Config 2 (m+m)}

def Compare (ν : State) (x : Config 2 (m+m)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ j in atTop,
    positive ν (positions x) i / (axial ν (i+1) / 2) ^ m ≤
      FirstZero.Ball.weight (axisIndex ν i) x *
        (positive ν x j / (axial ν (j+1) / 2) ^ m) + ε

def Comparison (ν : State) : Prop := ∃ᶠ m in atTop, Patch m (Compare ν)

theorem restrict {T U : Config 2 (m+m) → Prop} (h : Patch m T)
    (hw : ∀ y, Function.Injective y → Away y → T y → U y) : Patch m U := by
  obtain ⟨z, hi, hz, he, hc⟩ := h
  refine ⟨z, hi, hz, he, ?_⟩
  filter_upwards [hc, near hz, (UniqueCFT.isOpen_distinct_config _).eventually_mem hi]
    with y hy hy₁ hy₂
  apply mem_closure_iff_frequently.mpr
  exact ((mem_closure_iff_frequently.mp hy).and_eventually ((near hy₁).and
    ((UniqueCFT.isOpen_distinct_config _).eventually_mem hy₂))).mono
      fun w h => hw w h.2.2 h.2.1 h.1

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hg hν hS hp

theorem Compare.limit (h : Compare ν x) (hP : P ∈ clusterLaws ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hi : Function.Injective x) (hz : Away x) :
    channel (normalizedKernel P) (signs m m) (positions x) ≤
      FirstZero.Ball.weight (index P) x * channel (normalizedKernel Q) (signs m m) x := by
  obtain ⟨u, hu, h₁⟩ := realization hν hS hp hP
  obtain ⟨v, hv, h₂⟩ := realization hν hS hp hQ
  have ha := sites_along hg hν hS hp hu h₁
  have hb := sites_along hg hν hS hp hv h₂
  have hw : Tendsto (fun j => FirstZero.Ball.weight (axisIndex ν (u j)) x)
      atTop (𝓝 (FirstZero.Ball.weight (index P) x)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    exact tendsto_const_nhds.rpow (ha.1.const_mul 2) (.inl (radius_pos (hz i)).ne')
  apply le_of_forall_pos_le_add
  intro ε hε
  refine le_of_tendsto_of_tendsto (ha.charge _ (injective hi))
    ((hw.mul_const _).add_const ε) ?_
  filter_upwards [hu.eventually (h ε hε)] with i hi'
  refine ge_of_tendsto (((hb.charge _ hi).const_mul _).add_const ε) ?_
  filter_upwards [hv.eventually hi'] with j hj
  simpa only [normalized hν] using! hj

theorem Compare.often (h : Compare ν x) (hQ : Q ∈ clusterLaws ν S p)
    (hi : Function.Injective x) (hz : Away x) : Often ν S p Q x := by
  have hn : discrepancy Q x ≤ 0 := sub_nonpos.mpr (h.limit hg hν hS hp hQ hQ hi hz)
  have := visits_ne hν hS hp hQ
  intro ε hε
  have ht := (visit_limit hg hν hS hp hi hz).eventually_le_const (hn.trans_lt hε)
  exact (ht.mono fun j hj =>
    (div_le_iff₀ (pow_pos (half_pos (axial_pos hν _)) m)).mp hj).frequently

theorem Comparison.returns (h : Comparison ν) (hQ : Q ∈ clusterLaws ν S p) :
    Returns ν S p Q :=
  h.mono fun _ hm => restrict hm fun _ hi hz hc => hc.often hg hν hS hp hQ hi hz

theorem Comparison.primary (h : Comparison ν) (hQ : Q ∈ clusterLaws ν S p) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) :=
  (h.returns hg hν hS hp hQ).primary hg hν hS hp hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
