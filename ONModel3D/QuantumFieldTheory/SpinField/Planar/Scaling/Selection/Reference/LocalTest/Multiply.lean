module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Deletion

/-! Multipliers on the common test core commute with all finite report masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

def multiply (f : regular hk) : Module.End ℝ (regular hk) where
  toFun := times f
  map_add' g h := by
    apply Subtype.ext
    refine Lp.ext ?_
    change ⇑(times f (g+h)).val =ᵐ[q.toMeasure] ⇑((times f g).val + (times f h).val)
    filter_upwards [times_ae f (g+h),times_ae f g,times_ae f h,Lp.coeFn_add g.val h.val,
      Lp.coeFn_add (times f g).val (times f h).val] with z hu hv hw hx hy
    rw [hu,Pi.mul_apply,hy,Pi.add_apply,hv,hw,Pi.mul_apply,Pi.mul_apply]
    change (g+h).val z = _ at hx
    rw [hx,Pi.add_apply,mul_add]
  map_smul' c g := by
    apply Subtype.ext
    refine Lp.ext ?_
    change ⇑(times f (c • g)).val =ᵐ[q.toMeasure] ⇑(c • (times f g).val)
    filter_upwards [times_ae f (c • g),times_ae f g,Lp.coeFn_smul c g.val,
      Lp.coeFn_smul c (times f g).val] with z hu hv hx hy
    rw [hu,Pi.mul_apply,hy,Pi.smul_apply,hv,Pi.mul_apply]
    change (c • g).val z = _ at hx
    rw [hx,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem multiply_cut (S : Finset Site) (x : ↥S → A) (f g : regular hk) :
    times f (flag S x g) = flag S x (times f g) := by
  apply Subtype.ext
  refine Lp.ext ?_
  change _ =ᵐ[q.toMeasure] ⇑(cut S x (times f g).val)
  filter_upwards [times_ae f (flag S x g),times_ae f g,cut_ae S x g.val,
    cut_ae S x (times f g).val] with z hu hv hx hy
  change (flag S x g).val z = _ at hx
  rw [hu,Pi.mul_apply,hx,hy,hv,Pi.mul_apply]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
