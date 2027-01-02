module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Directional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Refinement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sum the physical derivative increments all the way to the measured terminal depth. The graph-size exponential is paid by the lower end of the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries Network
open Meet (PositiveScale depth window Refines)
open Meet.Weight (Room)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {F : Flow.Frame κ}
    {x y : X} {i k j : ℕ} {L M H C : ℝ}
    {w P : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {R : ℕ → F.Tone → ℝ} {a : Arm.Rate}
    {G : ℕ → ℕ → F.Tone → X → Direction}

theorem discount (hw : PositiveScale l w) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (L : ℝ) (B M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, ∀ u, 0 ≤ u → u ≤ B*window w s →
      K*exp (L*u)*exp (-c*depth w D s) ≤ w s^M/2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop
    (2*K+|L| * B+M)] with D hD
  filter_upwards [hw.large,hw.pos] with s hs hp u hu hh
  have h₁ := mul_le_mul_of_nonneg_left (Meet.lower_depth w D s) hc.le
  have h₂ := mul_le_mul_of_nonneg_right (show 2*K+|L| * B+M ≤ c*D from hD) (zero_le_one.trans hs)
  have h₃ := mul_le_mul (le_abs_self L) hh hu (abs_nonneg _)
  have h₄ : 2*K ≤ exp (2*K) := by linarith only [add_one_le_exp (2*K)]
  have h₅ := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) hs
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ 2,← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,show w s^M = exp (M*log (w s)) by rw [exp_natCast_mul,exp_log hp],
    exp_le_exp,show log (w s) = 1-window w s by unfold window; ring]
  linarith only [h₁,h₂,h₃,h₅,Nat.cast_nonneg (α := ℝ) M]

theorem refinement (hw : PositiveScale l w) (hr : Room l w P N)
    (h : Arm.Stage l F P N G R a C H) (i B M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, ∀ t, F.size t ≤ B*window w s →
      ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |fderiv ℝ (fun z => coeff (i+1) (G s (N s) t z)) x y -
       fderiv ℝ (fun z => coeff (i+1) (G s (depth w D s) t z)) x y| ≤ w s^M/2 := by
  obtain ⟨C',hC,c,hc,L,he⟩ := h.successive (i+1)
  have hb := fee_nonneg X i
  have hh : 0 ≤ fee X i / (1-exp (-c)) + fee X i :=
    add_nonneg (div_nonneg hb (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)))) hb
  filter_upwards [Meet.Weight.valid h.initial hw B,Meet.Weight.valid hC hw B,
    discount hw hc hh L B M] with D h₀ h₁ h₂
  filter_upwards [h₀,h₁,h₂,h.graded,he,hr.interior D,hr.graphs B]
    with s hu hv hp hg ha hn hP t ht x y hx hy
  let p := fun j => fderiv ℝ (fun z => coeff (i+1) (G s j t z)) x y
  let K := fee X i * exp (L*F.size t)
  have hk : 0 ≤ K := mul_nonneg hb (exp_pos _).le
  have hf : Refines c K (depth w D s) (p (depth w D s)) (p (N s)) := by
    refine ⟨N s,hn,p,rfl,by rw [sub_self,norm_zero]; exact mul_nonneg hk (exp_pos _).le,?_⟩
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    have hz := (hu _ ht).trans hj
    have h₃ := hg t (ht.trans hP) j (mem_Icc.mpr ⟨hz,hj'.le⟩)
    have h₄ := hg t (ht.trans hP) (j+1) (mem_Icc.mpr ⟨hz.trans (Nat.le_succ _),hj'⟩)
    have h₅ := ha t (ht.trans hP) j (mem_Ico.mpr ⟨(hv _ ht).trans hj,hj'⟩)
    rw [Real.norm_eq_abs]
    exact (directional h₃ h₄ (exp_pos _).le h₅ hx hy).trans_eq (by
      rw [sub_eq_add_neg,exp_add,neg_mul]; exact (mul_assoc ..).symm)
  rw [abs_sub_comm,← Real.norm_eq_abs]
  refine (hf.bound hc hk).trans ?_
  unfold K
  rw [mul_div_right_comm,← add_mul]
  exact hp _ (F.size_nonneg t) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
