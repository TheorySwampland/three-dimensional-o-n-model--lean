module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Comparison

/-! Integrate a density comparison against an arbitrary continuous test on
the observed sites, os/vector/bridge.md, lines 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open XY (angleWeight continuous_angleWeight)

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S T O : Finset I} {W V : (I → Circle) → ℝ} {J L : E → ℝ}
variable {F : (I → Circle) → ℝ}

def average (W F : (I → Circle) → ℝ) : ℝ :=
  (∫ z, F z * W z ∂XY.product I) / ∫ z, W z ∂XY.product I

def conditional (T : Finset I) (W F : (I → Circle) → ℝ) (b : I → Circle) :=
  pinned T (fun z => F z * W z) b / pinned T W b

def connected (T : Finset I) (W F : (I → Circle) → ℝ) (r : I → K) :=
  ∫ b, conditional T W F (b ∘ r) ∂XY.product K

theorem joint_comm (hd : Disjoint S T) (W : (I → Circle) → ℝ) (a b : I → Circle) :
    joint S T W a b = joint T S W b a := by
  simp only [joint,Finset.union_comm T S]
  apply pinned_congr
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · simp [fixAngles,h, Finset.disjoint_left.mp hd h]
  · simp [fixAngles,h, Finset.disjoint_left.mp hd.symm h]

theorem integral_marginal (hW : Continuous W) (hF : Continuous F)
    (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) :
    (∫ z, F z * marginal S W z ∂XY.product I) = average W F := by
  simp only [marginal,← mul_div_assoc,integral_div,integral_pinned S hW hF hd,average]

theorem integral_given (hs : Disjoint S T) (hW : Continuous W) (hF : Continuous F)
    (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) (b : I → Circle) :
    (∫ z, F z * given S T W z b ∂XY.product I) = conditional T W F b := by
  simp only [given,← mul_div_assoc,integral_div,joint_comm hs W _ b,conditional]
  rw [pinned_integral_mul hs.symm hW hF hd]
  rfl

theorem continuous_marginal (S : Finset I) (hW : Continuous W) :
    Continuous (marginal S W) :=
  (continuous_pinned S hW).div_const _

theorem continuous_conditional (T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (hF : Continuous F) : Continuous (conditional T W F) :=
  (continuous_pinned T (hF.fun_mul hW)).div (continuous_pinned T hW)
    fun b => (pinned_pos _ hW hp b).ne'

omit [Fintype K] in
theorem continuous_given_comp (S T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (r : I → K) : Continuous (fun p : (I → Circle) × (K → Circle) =>
      given S T W p.1 (p.2 ∘ r)) := by
  have hu := (continuous_comp_index r).comp (continuous_snd (X := I → Circle))
  exact ((continuous_pinned (S ∪ T) hW).comp
    ((continuous_fixAngles S).comp (continuous_fst.prodMk hu))).div
    ((continuous_pinned T hW).comp hu) (fun p => (pinned_pos T hW hp _).ne')

theorem continuous_wired (S T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (r : I → K) : Continuous (wired S T W r) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun a b => given S T W a (b ∘ r)) isCompact_univ
    (continuous_given_comp S T hW hp r).continuousOn (fun _ b _ hb => (hb (Set.mem_univ b)).elim))

theorem integral_wired (hs : Disjoint S T) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (hF : Continuous F) (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) (r : I → K) :
    (∫ z, F z * wired S T W r z ∂XY.product I) = connected T W F r := by
  have hc := (hF.comp continuous_fst).fun_mul (continuous_given_comp S T hW hp r)
  simp only [wired, ← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (ae_of_all _ fun b => integral_given hs hW hF hd (b ∘ r))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
