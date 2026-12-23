module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Retune

/-! A single double window has no vacuum reading, because its charge is not neutral. After any chain the next chain sees only the marks it carries itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Panel (weighted)
variable {I E J : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Graph I E} {w : I → ℝ} {W : J → I → ℝ}

theorem single_vacuum (g : Graph I E) (W : J → I → ℝ) (a : J) (r : I → ℝ) :
    Panel.background g W {a} r = 0 := by
  have hz (p n : I → ℕ) (h : ∑ i, p i ≠ ∑ i, n i) : Sector.residual g r p n = 0 := by
    have hz := Occupation.unbalanced g (p := p) (n := n) h r
    change Sector.tagged g r p n = 0 at hz
    rw [Sector.residual,hz,zero_div]
  have hd (x : I) : ∑ i, Occupation.double x i = 2 := by
    simp [Occupation.double,Occupation.unit,Finset.sum_add_distrib]
  have hh (Y : J → I) : Probe.harmonic g Y {a} r = 0 := by
    rw [Probe.harmonic,show ({a} : Finset J) = insert a ∅ from rfl,
      Probe.signs_insert _ (Finset.notMem_empty a)]
    simp only [Probe.signs,Finset.powerset_empty,Finset.sum_singleton,
      Probe.doubled,Finset.sum_empty,add_zero,zero_add,Finset.card_empty,pow_zero,div_one,
      Finset.empty_sdiff]
    rw [hz _ _ (by rw [hd]; simp),hz _ _ (by rw [hd]; simp)]
    norm_num
  simp only [Panel.background,Panel.average,hh,mul_zero,Finset.sum_const_zero]

variable [Nonempty I]

theorem next_single (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (a : J) {r : I → ℝ} (hr : 0 ≤ r) :
    Z g r * ENNReal.ofReal (Panel.mixed g w 1 W {a} r) =
      act (Marks.assigned (Marks.coeff W) {a} (mix g w w)) (Z g) r := by
  have h₀ : weighted g W {a} = fun _ => 0 := funext fun q => by
    rw [weighted,single_vacuum,ENNReal.ofReal_zero,mul_zero]
  have h₁ : weighted g W ∅ = Z g := funext fun q => by
    rw [weighted,Panel.background_empty,ENNReal.ofReal_one,mul_one]
  rw [Panel.action g hw hW _ hr,show ({a} : Finset J).powerset = {∅,{a}} by
      ext T; simp [Finset.subset_singleton_iff],
    Finset.sum_pair (Finset.singleton_nonempty a).ne_empty.symm,Finset.sdiff_empty,Finset.sdiff_self,
    h₀,h₁,Marks.act_zero,zero_add]

/-- The marks of two successive chains as one integral of the reading of the second. -/
theorem two_chains (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (a b : J) :
    ENNReal.ofReal (∫ r, Marks.total W {a} 1 r * Panel.mixed g w 1 W {b} r
        ∂Marks.ensemble g w 1) =
      act (Marks.assigned (Marks.coeff W) {a} (mix g w w))
        (act (Marks.assigned (Marks.coeff W) {b} (mix g w w)) (Z g)) 1 / Z g 1 := by
  rw [Marks.cost_eq g hw 1 hW {a} (Panel.mixed_cont g w 1 W {b})
    fun r hr _ => Panel.mixed_nonneg g hw 1 hW _ hr]
  congr 1
  rw [Marks.counted_eq _ _ _ _ (show Measurable (fun r =>
      Z g r * ENNReal.ofReal (Panel.mixed g w 1 W {b} r)) from (measurable_Z g).mul
    (Panel.mixed_cont g w 1 W {b}).measurable.ennreal_ofReal) zero_le_one,
    Marks.assigned_eq _ _ _ (measurable_act _ (measurable_Z g))]
  exact Marks.congr _ zero_le_one fun r hr _ =>
    congrArg (Marks.price (Marks.coeff W) {a} 1 r * ·) (next_single g hw hW b hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
