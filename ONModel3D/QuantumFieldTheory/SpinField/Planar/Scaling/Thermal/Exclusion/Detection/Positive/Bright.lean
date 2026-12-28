module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension

/-! Positive disk representatives on a varying sequence of spin
squares. One sequence of finite-rank kernels realizes both operators
on the whole countable table. The number of angular cells may depend
on a finite prefix of the table and the desired precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open ContinuousLinearMap (adjoint)
open FixedCenter.Large.Projection (lift)
open scoped InnerProductSpace Topology

namespace Collar

variable {ι : Type*} {l : Filter ι} {h : ι → ℕ}
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] {B : ∀ i, Extension (Square.Space (h i)) (H i)}
  {Ω E : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {μ : ∀ i, Measure (Ω i)}
  {Y : ∀ i, Fiberwise (μ i) (E i)}
  {R : ∀ i, H i →ₗᵢ[ℝ] Lp (E i) 2 (μ i)}
  {v : ℕ → ∀ i, H i}
  {w : ∀ i, Lp (E i) 2 (μ i)}

def Clamp (l : Filter ι) (B : ∀ i, Extension (Square.Space (h i)) (H i)) (Y : ∀ i, Fiberwise (μ i) (E i))
    (R : ∀ i, H i →ₗᵢ[ℝ] Lp (E i) 2 (μ i))
    (v : ℕ → ∀ i, H i) (w : ∀ i, Lp (E i) 2 (μ i)) : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ (m : ℕ) (c : ∀ i, Collar (μ i) (E i) (Fin m)),
    Tested l c Y w ∧
    (∀ᶠ i in l, (B i).Local (((c i).corrected (Y i)).pull (R i))) ∧
    (∀ᶠ i in l, ∀ f : Test ↥(square (h i)), (∀ x, 0 ≤ f x) →
      ∀ᵐ z ∂μ i, ∀ j, 0 ≤ ⟪R i ((B i).base (lift f)) z,((c i).bin z).cell j⟫_ℝ) ∧
    ∀ k < n, ∀ᶠ i in l,
      let P := (c i).projection.operator
      let x := R i (v k i)
      let A := (Y i).operator
      dist (P x) x ≤ ε ∧ dist (P (A x)) (A x) ≤ ε ∧
        dist (P (adjoint A x)) (adjoint A x) ≤ ε

def Target {r : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (A : Extension (Square.Space r) G) (Q : Kernel ↥(square r)) (T : Square.Map r) (U : G →L[ℝ] G)
    (b : ℕ → G) (n : ℕ) (ε : ℝ) : Prop :=
  FiniteRank Q ∧ Implements Q T ∧ ‖T‖ ≤ 1 ∧ Q.Bound 1 ∧
    ∀ k < n, dist (A.act T (b k)) (U (b k)) < ε ∧
      dist (adjoint (A.act T) (b k)) (adjoint U (b k)) < ε

set_option maxHeartbeats 500000 in
theorem Clamp.prefix (hc : Clamp l B Y R v w)
    (hv : ∀ k, Cyclic l w fun i => R i (v k i)) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∃ (Q : Kernel ↥(square (h i))) (T : Square.Map (h i)),
      Target (B i) Q T ((Y i).pull (R i)) (fun k => v k i) n (4 * ε) := by
  obtain ⟨m,c,ht,hl,hp,hs⟩ := hc n ε he
  have hs' := (eventually_all_finite (Set.finite_Iio n)).mpr hs
  have ha : ∀ᶠ i in l, ∀ k ∈ Set.Iio n,
      (∫ z, (c i).cost (Y i) (R i (v k i)) z ∂μ i) ≤ ε^2 := by
    refine (eventually_all_finite (Set.finite_Iio n)).mpr fun k _ => ?_
    exact (ht.cost_zero (hv k)).eventually_le_const (by positivity)
  filter_upwards [hp,hl,hs',ha] with i hi hi' h₁ h₂
  let V := (Finset.range n).image (fun k => v k i)
  have hr : (c i).Ready (Y i) (R i) V ε := by
    constructor
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact (h₁ k (Finset.mem_range.mp hk)).1
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact (h₁ k (Finset.mem_range.mp hk)).2.1
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact (h₁ k (Finset.mem_range.mp hk)).2.2
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact h₂ k (Finset.mem_range.mp hk)
  have hb := ((c i).corrected (Y i)).norm_pull (R i)
  have hp : ∀ f g : Test ↥(square (h i)), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      0 ≤ ⟪(B i).base (lift f),(((c i).corrected (Y i)).pull (R i))
        ((B i).base (lift g))⟫_ℝ := by
    intro f g hf hg
    change 0 ≤ ⟪(B i).base (lift f), adjoint (R i).toContinuousLinearMap
      (((c i).corrected (Y i)).operator (R i ((B i).base (lift g))))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hi f hf,hi g hg,
      ((c i).corrected (Y i)).operator_ae (R i ((B i).base (lift g)))] with z hz h'z he
    rw [he]
    exact ((c i).bin z).nonnegative ((Y i).op z) hz h'z
  obtain ⟨Q,T,hq,hT,hu,hb,ha⟩ := (B i).approximate hi' hb hp V he
  refine ⟨Q,T,hq,hT,hu,hb,fun k hk => ?_⟩
  have hm : v k i ∈ V := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  obtain ⟨h₁,h₂⟩ := ha _ hm
  obtain ⟨h₃,h₄⟩ := (c i).replacement (Y i) (R i) he.le hr hm
  have heq : ε + 3 * ε = 4 * ε := by ring
  exact ⟨(dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le h₁ h₃).trans_eq heq),
    (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le h₂ h₄).trans_eq heq)⟩

set_option maxHeartbeats 500000 in
theorem Clamp.realize (hc : Clamp l B Y R v w) (hh : Tendsto h l atTop)
    (hv : ∀ k, Cyclic l w fun i => R i (v k i)) :
    ∃ (Q : ∀ i, Kernel ↥(square (h i))) (T : ∀ i, Square.Map (h i)),
      (∀ᶠ i in l, FiniteRank (Q i) ∧ Implements (Q i) (T i) ∧ ‖T i‖ ≤ 1 ∧ (Q i).Bound 1) ∧
      ∀ k, Tendsto (fun i => dist ((B i).act (T i) (v k i)) ((Y i).pull (R i) (v k i))) l (𝓝 0) ∧
        Tendsto (fun i => dist (adjoint ((B i).act (T i)) (v k i))
          (adjoint ((Y i).pull (R i)) (v k i))) l (𝓝 0) := by
  let P (i : ι) (n : ℕ) := ∃ (Q : Kernel ↥(square (h i))) (T : Square.Map (h i)),
    Target (B i) Q T ((Y i).pull (R i)) (fun k => v k i) n (4 * tolerance n)
  have hp (n : ℕ) : ∀ᶠ i in l, P i n := hc.prefix hv n (tolerance_pos n)
  let d := fun i => Nat.findGreatest (P i) (h i)
  have hd : Tendsto d l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hh.eventually_ge_atTop n,hp n] with i hh' hi
    exact Nat.le_findGreatest (P := P i) hh' hi
  have hg : ∀ᶠ i in l, P i (d i) :=
    (hp 0).mono fun i hi => Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hi
  have aux (i : ι) : ∃ (Q : Kernel ↥(square (h i))) (T : Square.Map (h i)),
      P i (d i) → Target (B i) Q T ((Y i).pull (R i)) (fun k => v k i) (d i) (4 * tolerance (d i)) := by
    by_cases h' : P i (d i)
    · obtain ⟨Q,T,hT⟩ := h'
      exact ⟨Q,T,fun _ => hT⟩
    · exact ⟨⟨fun _ => 0,continuous_const,fun _ => le_rfl⟩,0,fun h => (h' h).elim⟩
  choose Q T hT using aux
  refine ⟨Q,T,?_,fun k => ?_⟩
  · filter_upwards [hg] with i hi
    obtain ⟨hf,hu,hn,hb,_⟩ := hT i hi
    exact ⟨hf,hu,hn,hb⟩
  · have hz := (tolerance_zero hd).const_mul 4
    rw [mul_zero] at hz
    constructor
    · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz
      filter_upwards [hg,hd.eventually_gt_atTop k] with i hi hki
      exact ((hT i hi).2.2.2.2 k hki).1.le
    · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz
      filter_upwards [hg,hd.eventually_gt_atTop k] with i hi hki
      exact ((hT i hi).2.2.2.2 k hki).2.le

end Collar
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
