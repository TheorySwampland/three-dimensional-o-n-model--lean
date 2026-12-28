module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Basic
public import NonzeroQFT.RegularityBump

/-! Product mollifiers approximate each nonzero, separated magnetic
point word in the radial Hilbert norm. All support restrictions follow
from a single configuration ball in the good domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry
open Insertion.Radial (Space state Good state_smooth inner_state vector)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}

open Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest configBump configBump_support
    configBump_mass configBump_integrable configBump_nonneg)

variable {x : Config 2 n} {r ε : ℝ}

private theorem unit_support (v : Point 2) (hr : 0 < r) :
    tsupport ⇑(unitBumpTest v r hr) ⊆ closedBall v r :=
  closure_minimal (isUnitBumpAt_unitBumpTest v r hr).support isClosed_closedBall

theorem bump_valid (hr : 0 < r) (hx : ∀ y ∈ closedBall x r, Good y) :
    Valid (fun i => unitBumpTest (x i) r hr) := by
  refine ⟨fun i => (isCompact_closedBall (x i) r).of_isClosed_subset
    (isClosed_tsupport _) (unit_support _ hr), ?_, ?_⟩
  · intro i y hy
    have he := mem_closedBall.mp (unit_support _ hr hy)
    let z : Config 2 n := fun k => if k = i then y else x k
    have hz : z ∈ closedBall x r := by
      rw [mem_closedBall, dist_pi_le_iff hr.le]
      intro k
      by_cases h : k = i
      · subst k
        simpa [z] using he
      · simpa [z, h] using hr.le
    have h := hx z hz
    simpa only [z, ↓reduceIte] using And.intro (h.2.1 i) (h.2.2 i)

  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    have he := mem_closedBall.mp (unit_support _ hr hi)
    have he' := mem_closedBall.mp (unit_support _ hr hj)
    let z : Config 2 n := fun k => if k = i ∨ k = j then y else x k
    have hz : z ∈ closedBall x r := by
      rw [mem_closedBall, dist_pi_le_iff hr.le]
      intro k
      by_cases h : k = i ∨ k = j
      · rw [show z k = y by simp [z, h]]
        rcases h with rfl | rfl
        · exact he
        · exact he'
      · simpa [z, h] using hr.le
    exact hij ((hx z hz).1 (show z i = z j by simp [z]))

theorem approximate (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (hε : 0 < ε) :
    ∃ f : Fin n → RealTest, Valid f ∧ dist (window G Δ l f) (state G Δ l x) < ε := by
  have hs := (state_smooth hc l hx).continuousAt.tendsto
  have he := Metric.tendsto_nhds.mp hs (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hx.eventually he)
  have hf := bump_valid hr (x := x) (fun y hy => (hb hy).1)
  let w := configBump x r hr
  let v := state G Δ l x
  have hw : Integrable w := configBump_integrable x r hr
  have hm : ∫ y, w y = 1 := configBump_mass x r hr
  have ht : Integrable (fun y => w y • state G Δ l y) := integrable hc l hf
  refine ⟨_, hf, ?_⟩
  rw [dist_eq_norm]
  change ‖(∫ y, w y • state G Δ l y) - v‖ < ε
  have hv : ∫ y, w y • v = v := by rw [integral_smul_const, hm, one_smul]
  rw [← hv, ← integral_sub ht (hw.smul_const v)]
  have hbound (y : Config 2 n) :
      ‖w y • state G Δ l y - w y • v‖ ≤ w y * (ε / 2) := by
    by_cases hy : w y = 0
    · simp [hy]
    have hdist : dist (state G Δ l y) v < ε / 2 :=
      (hb (configBump_support x r hr (Function.mem_support.mpr hy))).2
    have hp : 0 ≤ w y := configBump_nonneg x r hr y
    rw [dist_eq_norm] at hdist
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hdist.le hp
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε / 2))
    (Eventually.of_forall hbound)) ?_
  rw [integral_mul_const, hm, one_mul]
  exact half_lt_self hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
