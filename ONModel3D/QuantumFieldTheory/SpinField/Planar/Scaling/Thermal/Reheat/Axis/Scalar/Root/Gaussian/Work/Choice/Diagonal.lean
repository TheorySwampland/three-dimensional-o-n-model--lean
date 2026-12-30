module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Limit.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Window.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Sight

/-! Choose reciprocal meshes after the dyadic pitch, retaining the uniform continuum reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}

def Sequence.accurate (q : Sequence S Q) (d : Design) (l : Fin m → Fin 2)
    (r D : ℝ) (j i k : ℕ) : Prop :=
  ∀ p t : Fin 3, ∀ w : Fin m → Site,
    position (mesh (q.n i)) ∘ w ∈ domain m r D →
      |entry (q.b i) (q.z i) (q.table d j i p t) l w -
        d.limitTensor S Q m l (position (mesh (q.n i)) ∘ w) p t 0| ≤ tolerance k

structure Diagonal (q : Sequence S Q) (d : Design) (l : Fin m → Fin 2) (r D : ℝ) where
  j : ℕ → ℕ
  i : ℕ → ℕ
  level : Tendsto j atTop atTop
  lattice : Tendsto i atTop atTop
  ratio : Tendsto (fun k => (mesh (q.n (i k))).val / fraction (j k)) atTop (𝓝 0)
  accurate : ∀ k, q.accurate d l r D (j k) (i k) k

theorem Sequence.diagonal (q : Sequence S Q) {K : Set (FieldLaw 2)} {H : ℝ}
    (h : d.Settled S K H 0 1) (hH : 0 ≤ H)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Y ∈ K, ∀ t : ℝ, action t Y ∈ K)
    (hQ : Q ∈ K) (hf : Motion.Regular (d.limitTensor S Q))
    (l : Fin m → Fin 2) (hr : 0 < r) (D : ℝ)
    {g : ℝ → ℕ → ℝ} (hdef : ∀ ε > (0:ℝ),
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, |g h i| ≤ ε) :
    ∃ u : Diagonal q d l r D, Tendsto (fun k => g (fraction (u.j k)) (u.i k)) atTop (𝓝 0) := by
  have hfr : Tendsto fraction atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_bound.tendsto_zero,.of_forall fraction_pos⟩
  have hav (k : ℕ) : ∃ j i : ℕ, k ≤ j ∧ k ≤ i ∧
      (mesh (q.n i)).val / fraction j ≤ tolerance k ∧ q.accurate d l r D j i k ∧
      |g (fraction j) i| ≤ tolerance k := by
    have hk : 0 < tolerance k := by unfold tolerance; positivity
    have ha := q.uniform h hH hS hg hη hc hC hK hKi hQ hf
      (show 0 < min 1 (r/16) by positivity) (min_le_left ..) (compact_domain m r D)
      (fun _ hy => hy.2) l hk
    obtain ⟨j,hj,ha,hg⟩ := ((eventually_ge_atTop k).and
      (ha.and (hfr.eventually (hdef _ hk)))).exists
    have ht := Tendsto.div_const (show Tendsto (fun i => (mesh (q.n i)).val) atTop (𝓝 0)
      from q.real.fine) (fraction j)
    rw [zero_div] at ht
    obtain ⟨i,hi,ht,ha,hg⟩ := ((eventually_ge_atTop k).and
      ((ht.eventually_le_const hk).and (ha.and hg))).exists
    exact ⟨j,i,hj,hi,ht,ha,hg⟩
  choose j i hj hi hr ha hg using hav
  have ht : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (k : ℕ) : 0 ≤ (mesh (q.n (i k))).val / fraction (j k) :=
    div_nonneg (mesh _).property.le (fraction_pos _).le
  refine ⟨⟨j,i,tendsto_atTop_mono hj tendsto_id,tendsto_atTop_mono hi tendsto_id,
    squeeze_zero hm hr ht,ha⟩,?_⟩
  exact squeeze_zero_norm (fun k => hg k) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
