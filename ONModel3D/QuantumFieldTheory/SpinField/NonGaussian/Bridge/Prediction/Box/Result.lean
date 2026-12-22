module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Face
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result

/-! A fixed enlargement retains at least half the correlation between any two interior sites. The required factor works at every integer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open Filter MeasureTheory
open Threshold
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {o x y : Site} {r R : ℕ} {Λ : Finset Site} {a b : ↥Λ}
local notation "g" => freeGraph betaChi_pos.le Λ

theorem kept_lower (hν : IsFreeBoundaryState betaChi ν)
    (hx : x-o ∈ box r) (hy : y-o ∈ box r) (hr : 2*r ≤ R)
    {d : ℝ} (hd : 0 ≤ d) (hs : d + 12 * axial ν R < twoPoint ν (y-x)) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      ENNReal.ofReal d ≤ ∑' w, kept o R a b w := by
  have ht : Tendsto (fun V : Finset Site => freeResponse betaChi_pos.le V x y)
      atTop (𝓝 (twoPoint ν (y-x))) := by
    rw [StatisticalMechanics.free_unique hν free_at_chi,twoPoint_eq]
    exact tendsto_freeResponse betaChi_pos.le (Ω := id) (l := atTop)
      (fun s => eventually_ge_atTop s) x y
  filter_upwards [six_faces hν hx hy hr,ht.eventually (lt_mem_nhds hs)] with V hv hf
  intro a b ea eb
  have hm := hv a b ea eb
  subst x y
  simp only [freeResponse,dite_eq_left (And.intro a.property b.property)] at hf
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (12 * axial ν R))
    ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_add hd (mul_nonneg (by norm_num) (axial_nonneg hν R))]
  exact (ENNReal.ofReal_le_ofReal hf.le).trans hm

theorem inner_lower (hν : IsFreeBoundaryState betaChi ν) (hx : x-o ∈ box r)
    (hy : y-o ∈ box r) : axial ν (6*r) ≤ twoPoint ν (y-x) := by
  have hh : y-x ∈ box (2*r) := by
    rw [box_mem_iff]
    intro i
    have ha := (box_mem_iff _ _).mp hx i
    have hb := (box_mem_iff _ _).mp hy i
    simp only [Pi.sub_apply] at ha hb ⊢
    omega
  exact Charge.twoPoint_axis_le hν ((Charge.Cube.l1_le hh).trans (by omega))

def Shrink (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ) : Prop :=
  2 ≤ L ∧ ∀ r : ℕ, 0 < r → 32 * axial ν (L*r) ≤ axial ν (6*r)

theorem shrink (hν : IsFreeBoundaryState betaChi ν) : ∃ L, Shrink ν L := by
  obtain ⟨d,hd,h⟩ := Qualification.fixed_axial_drop hν (by norm_num : (0:ℝ) < 32)
  refine ⟨d*6,by omega,fun r hr => ?_⟩
  rw [mul_assoc d]
  exact h _ (by positivity)

theorem Shrink.half {L : ℕ} (hL : Shrink ν L) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hx : x-o ∈ box r) (hy : y-o ∈ box r) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      ENNReal.ofReal (twoPoint ν (y-x)/2) ≤ ∑' w, kept o (L*r) a b w := by
  refine kept_lower hν hx hy (Nat.mul_le_mul_right r hL.1)
    (half_pos (twoPoint_pos hν _)).le ?_
  linarith only [(hL.2 r hr).trans (inner_lower hν hx hy),axial_pos hν (L*r)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
