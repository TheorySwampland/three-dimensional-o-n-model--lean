module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
public import UniqueCFT.Entropy.Pulse.Short.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The rectangle exterior estimate on the original free boxes passes
to each bounded external test at the same physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox lineBox_disjoint)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Pulse.Short (ExteriorBound mutual_le_of_bounded)
open UniqueCFT.Geometry.Wedge (Net)
open Window.Pulse

open scoped Topology

private theorem closure_inside (x y W D : ℝ) {d : ℝ} (hd : 0 < d) :
    closure (lineBox x y W D) ⊆ lineBox (x-d) (y-d) (W+2*d) (D+2*d) := by
  let K : Set ℂ := {z | x ≤ z.re ∧ z.re ≤ x+W ∧ y ≤ z.im ∧ z.im ≤ y+D}
  have hK : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  have he : closure (lineBox x y W D) ⊆ K :=
    closure_minimal (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩) hK
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he hz
  exact ⟨by linarith only [h₁,hd],by linarith only [h₂,hd],
    by linarith only [h₃,hd],by linarith only [h₄,hd]⟩

theorem exterior_closure {x y W D d : ℝ} (hd : 0 < d) {B : Set ℂ}
    (hB : B ⊆ (closure (lineBox (x-d) (y-d) (W+2*d) (D+2*d)))ᶜ) :
    Disjoint (closure (lineBox x y W D)) (closure B) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  exact closure_minimal (hB.trans (compl_subset_compl.mpr subset_closure))
    (isOpen_lineBox _ _ _ _).isClosed_compl hz' (closure_inside x y W D hd hz)

theorem exterior_cost {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    {ω : Circle × ℂ} {C d₀ x y W D d ε : ℝ} (h : Tube.Box.Bound Plane.layer Plane.record ω C d₀)
    (hW : 0 < W) (hD : 0 < D) (hd : 0 < d) (hε : 0 < ε) {B : Set ℂ} (hw : Sweep.Window B)
    (hB : B ⊆ (closure (lineBox (x-d) (y-d) (W+2*d) (D+2*d)))ᶜ) :
    ∀ᶠ j in Light.mesh U,
      (test t (fun _ => ω) (lineBox x y W D)).cost (test t (fun _ => ω) B) j <
        C*(1+max W D/d)+ε := by
  let A := lineBox x y W D
  let P := test t (fun _ => ω) A
  let Q := test t (fun _ => ω) B
  have hA : Sweep.Window A := ⟨(isOpen_lineBox x y W D).measurableSet,isBounded_lineBox x y W D⟩
  apply Light.eventually_mesh.mpr
  have hN : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  filter_upwards [(hN.const_mul_atTop hd).eventually_ge_atTop d₀] with i hi
  let N := exp (t i)
  have hN' : 0 < N := exp_pos _
  have hind : ∀ j ∈ P i 0, InRectangle (N*x) (N*y) (N*W) (N*D) (position ω j) := by
    intro j hj
    obtain ⟨z,hz,hz'⟩ := (mem_sites (hA.magnify hN').bounded).mp hj
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
    rw [← hz']
    unfold InRectangle
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,← mul_add,mul_le_mul_iff_right₀ hN']
    exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩
  have hout : ∀ j ∈ Q i 0, Outside (N*x) (N*y) (N*W) (N*D) (N*d) (position ω j) := by
    intro j hj
    obtain ⟨z,hz,hz'⟩ := (mem_sites (hw.magnify hN').bounded).mp hj
    rw [← hz']
    unfold Outside
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,← mul_add,← mul_sub,
      mul_le_mul_iff_right₀ hN']
    by_contra! hs
    exact hB hz (subset_closure (show z ∈ lineBox (x-d) (y-d) (W+2*d) (D+2*d) from
      ⟨hs.1,by linarith only [hs.2.1],hs.2.2.1,by linarith only [hs.2.2.2]⟩))
  have hdis : Disjoint (P i 0) (Q i 0) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨a,ha,ha'⟩ := (mem_sites (hA.magnify hN').bounded).mp hj
    obtain ⟨b,hb,hb'⟩ := (mem_sites (hw.magnify hN').bounded).mp hj'
    have he : a=b := by
      simpa only [inv_smul_smul₀ hN'.ne'] using congrArg (fun z : ℂ => N⁻¹ • z) (ha'.trans hb'.symm)
    exact (Set.disjoint_left.mp (lineBox_disjoint x y W D hd)) (he ▸ ha) (hB hb)
  have hi' : d₀ ≤ N*d := by rw [mul_comm]; exact hi
  have hb := h (N*x) (N*y) (N*W) (N*D) (N*d) (mul_nonneg hN'.le hW.le)
    (mul_nonneg hN'.le hD.le) (lt_of_lt_of_le (mul_pos hN' hW) (le_max_left _ _))
    (mul_pos hN' hd) hi'
  filter_upwards [hb, Plane.Limit.eventually_layer (P i 0), Plane.Limit.eventually_layer (Q i 0)]
    with n hn hpn hqn
  have hl := hn (Z := ∅) (P := P i 0) (Q := Q i 0) (Finset.empty_subset _)
    (by simpa using hpn) (by simpa using hqn) hdis hind hout
  rw [← mul_max_of_nonneg _ _ hN'.le, mul_div_mul_left _ _ hN'.ne'] at hl
  exact (Light.Patch.limit (A := P) (C := Q) i n hdis hpn hqn).eventually_lt_const
    (hl.trans_lt (lt_add_of_pos_right _ hε))

theorem physical_exterior {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {l : Filter Light.Index} [l.NeBot]
    (ht : Tendsto t U atTop) (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hPairs : Pairs Ω (planeNet N) t l) :
    ∃ C : ℝ, 0 ≤ C ∧ ExteriorBound Ω (planeNet N) C := by
  obtain ⟨C,d₀,hC,_,h⟩ := Prior.rectangle
  obtain ⟨ω,hω,hbound⟩ := (ae_mem_cell.and h).exists
  refine ⟨C,hC,?_⟩
  intro x y W D d hW hD hd F hf hF
  apply mutual_le_of_bounded hΩ hm isClosed_closure.isOpen_compl (lineBox_disjoint x y W D hd) hf hF
  intro B ho hb hB
  let A := lineBox x y W D
  have ha : Sweep.Window A := ⟨(isOpen_lineBox x y W D).measurableSet,isBounded_lineBox x y W D⟩
  have hw : Sweep.Window B := ⟨ho.measurableSet,hb⟩
  have hs := hPairs (fun _ => ω) (fun _ => hω) (isOpen_lineBox x y W D) ha ho hw
    (exterior_closure hd hB)
  by_contra! ht'
  let ε := (mutualInfo Ω F (planeNet N B) - C*(1+max W D/d))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr ht')
  have he : C*(1+max W D/d)+ε < mutualInfo Ω F (planeNet N B) := by
    unfold ε
    linarith only [ht']
  have hhigh := hs.factor (Light.Patch.positive _ _) (Light.Patch.normalized _ _) hΩ
    (hm.locality ((lineBox_disjoint x y W D hd).mono_right hB)) hf hF he
  have hlow := (exterior_cost ht hbound hW hD hd hε hw hB).filter_mono hl
  obtain ⟨i,hh,hh'⟩ := (hhigh.and hlow).exists
  exact hh.not_gt hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
