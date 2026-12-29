module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Limit

/-! Angular separation of two prepared insertions of potentially
different energies. Use one common vacuum column and take the difference
of the two determinants before passing to the limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Dose.Leg
open Dose.Neutral (MatrixElement wedge)
open Dose.Leg.Insert (evenForm oddForm buffer)
open Dose.Neutral.Angular (step)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {i : Fin 3} {E : Type}
  {Y : Option E → Magnetic K Δ} {v w : E}

def matrix (i : Fin 3) (Y : Option E → Magnetic K Δ)
    (k : ℕ) (b : Bool) : MatrixElement E :=
  fun v w => ⟪Y v,normalized (magneticExtension K) Δ Δ (buffer k)
    (if b then Y w else flip K Δ i (Y w))⟫_ℝ

theorem split (h : Dose.Leg.Geometry K Δ) (i : Fin 3)
    (Y : Option E → Magnetic K Δ) {k : ℕ} (hk : UnitRadius (buffer k)) (v w : Option E) :
    matrix i Y k true v w = evenForm i Y k v w + buffer k * oddForm i Y k v w ∧
    matrix i Y k false v w = evenForm i Y k v w - buffer k * oddForm i Y k v w := by
  have hh := h.separate hk i (Y v) (Y w)
  dsimp only at hh
  have hr : buffer k * ((buffer k)^(Δ+1))⁻¹ = ((buffer k)^Δ)⁻¹ := by
    rw [Real.rpow_add hk.1,Real.rpow_one,mul_inv,mul_left_comm,mul_inv_cancel₀ hk.1.ne',mul_one]
  simp only [matrix,ite_true,Bool.false_eq_true,ite_false,evenForm,oddForm,Insert.form,
    normalized,smul_apply,real_inner_smul_right,hh.1,hh.2]
  rw [← mul_assoc (buffer k),hr,mul_add,mul_sub]
  exact ⟨rfl,rfl⟩

def cross (B D : MatrixElement E) (v w : E) :=
  B (some v) (some w) * D none none + D (some v) (some w) * B none none -
    B (some v) none * D none (some w) - D (some v) none * B none (some w)

theorem cross_zero (h : Dose.Leg.Geometry K Δ) {k : ℕ} (hk : UnitRadius (buffer k))
    (hw : ∀ b : Bool, wedge (matrix i Y k b) v w = 0) :
    cross (evenForm i Y k) (oddForm i Y k) v w = 0 := by
  have hp := hw true
  have hm := hw false
  simp only [wedge,(split h i Y hk _ _).1,(split h i Y hk _ _).2] at hp hm
  apply mul_left_cancel₀ (mul_pos two_pos hk.1).ne'
  rw [mul_zero,cross]
  linear_combination hp - hm

theorem product (h : Dose.Leg.Geometry K Δ)
    {a b : Option E → ℝ}
    (hm : ∀ x y, Tendsto (fun k => evenForm i Y k x y) atTop (𝓝 (a x * a y)) ∧
      Tendsto (fun k => oddForm i Y k x y) atTop (𝓝 (b x * b y)))
    (hw : ∀ᶠ k in atTop, ∀ s, wedge (matrix i Y k s) v w = 0) :
    (a (some v) * b none - b (some v) * a none) *
      (a (some w) * b none - b (some w) * a none) = 0 := by
  let u := some v
  let t := some w
  have hl := ((((hm u t).1.mul (hm none none).2).add
    ((hm u t).2.mul (hm none none).1)).sub
    ((hm u none).1.mul (hm none t).2)).sub ((hm u none).2.mul (hm none t).1)
  have hz : Tendsto (fun k => cross (evenForm i Y k) (oddForm i Y k) v w) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Insert.small,hw] with k hk hk'
    exact (cross_zero h hk.2.1 hk').symm
  have he := tendsto_nhds_unique hl hz
  unfold u t at he
  linear_combination he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
