module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Slot

/-! The two primary slots at the fixed points contribute opposite
dilation charges and no special charge. Hence only the stress
variation survives in the differential equation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Construction Construction.ContactGrid
open Tier.Ward (Velocity)
open Tower.Charge (charge Isolates isolated_small Realization word_linear word_project word_null
  tensorAction)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {m : ℕ} {Δ B : ℝ} (F : Realization P Δ B)

theorem primary (l : Fin m → F.Label) {y : Config 2 m} (hy : Function.Injective y)
    {i : Fin m} {x : E} (hl : l i = F.point x) (hx : F.action.Primary 3 (P.project x))
    {g : Point 2 → ℝ} (hg : Isolates y i g) (b : Point 2) (c : ℝ) :
    charge F.kernel F.stress l y (fun w => (c • Velocity.D.field + drift b) (w-y i)) g =
      c * (3 * F.kernel m l y) := by
  have hd : charge F.kernel F.stress l y (fun w => Velocity.D.field (w-y i)) g =
      3 * F.kernel m l y := by
    rw [F.slot l hy i x hl .D hg,Velocity.act,hx.eigen]
    have hp := word_project F.readings F.joint F.degree F.point_eq l i hy x
    rw [← hl,Function.update_eq_self] at hp
    rw [hp]
    exact (word_linear F.joint F.readings.growing F.point_eq l i hy).map_smul 3 (P.project x : E)
  have hk (a : Fin 3) :
      charge F.kernel F.stress l y (fun w => (Velocity.K a).field (w-y i)) g = 0 := by
    rw [F.slot l hy i x hl (.K a) hg,Velocity.act,hx.kill]
    exact word_null F.readings F.joint F.degree F.point_eq l i hy P.null.zero_mem
  rw [charge_expansion F.joint l hy hg,hd]
  simp only [hk,mul_zero,Finset.sum_const_zero,add_zero]

theorem stationary {x y : E} (hx : F.action.Primary 3 (P.project x))
    (hy : F.action.Primary 3 (P.project y)) {p w : Point 2} (hw : w ≠ 0)
    (hi : Function.Injective (![p,0,w] : Config 2 3)) (s : Fin 3 × Fin 3) :
    tensorAction F.kernel F.stress ![F.stress s,F.point x,F.point y]
      ![p,0,w] (field w) 0 (Insertion.pair s) = 0 := by
  let l := ![F.stress s,F.point x,F.point y]
  let q : Config 2 3 := ![p,0,w]
  have his (i : Fin 3) : ∃ g, Isolates q i g := by
    obtain ⟨r,hr⟩ := (isolated_small hi i).exists
    exact ⟨_,hr⟩
  choose g hg using his
  have h₀ := F.tensor l 0 s rfl hi (field_smooth w) (field_killing w)
    (hg 0).smooth (hg 0).compact (hg 0).here (hg 0).there
  have h₁ : charge F.kernel F.stress l q (field w) (g 1) = 3 * F.kernel 3 l q := by
    have he := primary F l hi (i := 1) rfl hx (hg 1) (inversion w) 1
    simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,one_smul,sub_zero,one_mul,field_form] using he
  have h₂ : charge F.kernel F.stress l q (field w) (g 2) = -(3 * F.kernel 3 l q) := by
    rw [field_center hw]
    have he := primary F l hi (i := 2) rfl hy (hg 2) (inversion w) (-1)
    simpa only [show (![p,0,w] : Config 2 3) 2 = w from rfl,neg_one_smul,neg_one_mul,drift_form] using he
  have ht := field_total F.joint F.total l hi hg w
  rw [Fin.sum_univ_three,h₀,h₁,h₂] at ht
  rw [add_assoc,add_neg_cancel,add_zero] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
