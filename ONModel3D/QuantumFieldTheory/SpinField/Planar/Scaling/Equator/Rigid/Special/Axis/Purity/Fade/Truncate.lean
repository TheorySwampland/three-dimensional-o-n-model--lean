module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Vary
import Mathlib.Tactic.Choose
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Truncating a row of nonnegative readings gives a matrix with nonnegative
entries at each fixed digit depth. Compactness preserves all these inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Equator.Loop.Time.Light.Edge (Truncates Reduced digit digit_strong)
open Equator.Loop.Time.Light.Edge.Coarse (act norm_act_sub restrict_le)
open Metric
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)}
  {X : Ultra.operators Wave.Layer} {i : ℕ} {B : Finset UniqueCFT.Entropy.Sweep.Site}

/-- Entrywise nonnegativity on all digits of a finite set of sites along a row. -/
def BrightRow (W : Ultrafilter (ℕ × ℕ)) (X : Ultra.operators Wave.Layer) (i : ℕ)
    (B : Finset UniqueCFT.Entropy.Sweep.Site) : Prop :=
  ∀ᶠ q : ℕ × ℕ in W, ∃ hs : block q.2 B ⊆ Patch.total (i,q),
    ∃ M : Matrix (Row (block q.2 B)) (Row (block q.2 B)) ℂ,
      X.val (i,q) = Wave.onRegion hs M ∧ ∀ x y, 0 ≤ M x y

private theorem depth (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : BrightRow W X i B) (hK : ∀ p, ‖X.val p‖ ≤ 1) (d : ℕ) :
    ∃ N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ,
      (∀ q, ‖N q‖ ≤ 1) ∧ (∀ q x y, 0 ≤ N q x y) ∧ ∀ᶠ q in W,
        Reduced B d (i,q) 1 (X.val (i,q)) (act (block d B) (N q) (i,q)) := by
  classical
  let T (q : ℕ × ℕ) (M : Matrix (Row (block d B)) (Row (block d B)) ℂ) :=
    Reduced B d (i,q) 1 (X.val (i,q)) (act (block d B) M (i,q))
  let P (q : ℕ × ℕ) := ∃ M : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖M‖ ≤ 1 ∧ (∀ x y, 0 ≤ M x y) ∧ T q M
  have he : ∀ᶠ q in W, P q := by
    filter_upwards [hX,(Edge.digits_row hW).eventually (eventually_ge_atTop d)] with q hq hd
    obtain ⟨hs,M,hM,hm⟩ := hq
    have hb := hK (i,q)
    rw [hM,Edge.norm_onRegion] at hb
    dsimp only [P,T]
    rw [hM]
    exact reduced (p := (i,q)) hd hs M hb hm
  have hh (q : ℕ × ℕ) : ∃ M : Matrix (Row (block d B)) (Row (block d B)) ℂ,
      ‖M‖ ≤ 1 ∧ (∀ x y, 0 ≤ M x y) ∧ (P q → T q M) := by
    by_cases h : P q
    · obtain ⟨M,hM,hm,ht⟩ := h
      exact ⟨M,hM,hm,fun _ => ht⟩
    exact ⟨0,by simp,fun _ _ => le_rfl,fun h' => (h h').elim⟩
  choose N hn hn' hh' using hh
  exact ⟨N,hn,hn',he.mono hh'⟩

attribute [local irreducible] Plane.restrict

set_option maxHeartbeats 1800000 in
theorem truncate (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : BrightRow W X i B) (hK : ∀ p, ‖X.val p‖ ≤ 1) (d : ℕ) :
    ∃ M : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖M‖ ≤ 1 ∧ (∀ x y, 0 ≤ M x y) ∧
      Truncates ν W i B 1 d X (digit hν (block d B) M) := by
  let s := block d B
  obtain ⟨N,hN,hn,hr⟩ := depth hW hX hK d
  have hm : closedBall (0 : Matrix (Row s) (Row s) ℂ) 1 ∈ W.map N :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun q => mem_closedBall_zero_iff.mpr (hN q))
  obtain ⟨M,hM,hlim⟩ := IsCompact.ultrafilter_le_nhds'
    (isCompact_closedBall (0 : Matrix (Row s) (Row s) ℂ) 1) (W.map N) hm
  have hNM : Tendsto N W (𝓝 M) := hlim
  refine ⟨M,mem_closedBall_zero_iff.mp hM,?_,N,hN,hr,fun x => ?_⟩
  · intro a b
    let _ := Complex.orderClosedTopology
    have ha : Continuous (fun F : Matrix (Row s) (Row s) ℂ => F a b) :=
      continuous_id.matrix_elem a b
    exact ge_of_tendsto ((ha.tendsto M).comp hNM) (.of_forall fun q => hn q a b)
  have hfixed := (digit_strong hν s M (pure i) x).comp (Edge.eventually_row hW i)
  have herr : Tendsto (fun q => ‖N q - M‖ * ‖x‖) W (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using
      ((hNM.sub (tendsto_const_nhds (x := M))).norm).mul_const ‖x‖
  have hsum := herr.add hfixed
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  let R := Plane.restrict ν (i,q)
  let F := act s (N q) (i,q)
  let G := act s M (i,q)
  change ‖F (R x) - R (digit hν s M x)‖ ≤
    ‖N q - M‖ * ‖x‖ + ‖G (R x) - R (digit hν s M x)‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G (R x)) _).trans (add_le_add ?_ le_rfl)
  change ‖(F - G) (R x)‖ ≤ _
  exact ((F - G).le_opNorm (R x)).trans (mul_le_mul (norm_act_sub s (N q) M (i,q))
    (restrict_le (i,q) x) (norm_nonneg _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
