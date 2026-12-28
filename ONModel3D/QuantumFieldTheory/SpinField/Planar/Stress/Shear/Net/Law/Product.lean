module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Punctured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! The ordinary magnetic monomial in L², including degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation

variable {μ : FieldLaw 2} {m n : ℕ} {x : Point 2} {r : ℝ}

theorem memLp_product (hm : HasProducts μ) (f : Fin n → SpinTest 2) :
    MemLp (fun ω => ∏ i, ω (f i)) 2 μ.toMeasure := by
  refine (memLp_two_iff_integrable_sq (hm n f).aestronglyMeasurable).mpr ?_
  simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, sq] using
    hm (n+n) (Fin.append f f)

def product (hm : HasProducts μ) (f : Fin n → SpinTest 2) : Space μ :=
  (memLp_product hm f).toLp _

theorem product_ae (hm : HasProducts μ) (f : Fin n → SpinTest 2) :
    ∀ᵐ ω ∂μ.toMeasure, product hm f ω = ∏ i, ω (f i) :=
  (memLp_product hm f).coeFn_toLp

theorem inner_product (hm : HasProducts μ) (f : Fin n → SpinTest 2) (g : Fin m → SpinTest 2) :
    ⟪product hm f, product hm g⟫_ℝ = mixedMoment μ (Fin.append f g) := by
  rw [show product hm g = (memLp_product hm g).toLp _ from rfl, inner_toLp, mixedMoment]
  refine integral_congr_ae ?_
  filter_upwards [product_ae hm f] with ω hω
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  exact congrArg (· * _) hω

theorem product_component (hm : HasProducts μ) (f : Fin n → SpinTest 2) :
    product hm f = ∑ l : Fin n → Fin 2,
      product hm (fun i => componentTest (l i) (projectTest (N := 2) (l i) (f i))) := by
  let G (l : Fin n → Fin 2) (i : Fin n) :=
    componentTest (N := 2) (l i) (projectTest (N := 2) (l i) (f i))
  have hh : ∀ᵐ ω ∂μ.toMeasure, ∀ l, product hm (G l) ω = ∏ i, ω (G l i) :=
    ae_all_iff.mpr fun _ => product_ae hm _
  apply Lp.ext
  filter_upwards [product_ae hm f, hh,
    Lp.coeFn_finsetSum Finset.univ (fun l => product hm (G l))] with ω hω he hs
  change product hm f ω = (∑ l, product hm (G l)) ω
  rw [hω, hs, Finset.sum_apply]
  simp_rw [he]
  have hp (i) : ω (f i) = ∑ j : Fin 2, ω (componentTest j (projectTest (N := 2) j (f i))) := by
    rw [← map_sum]
    exact congrArg ω (sum_component_project (f i)).symm
  simp_rw [hp]
  exact Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
    (fun i j => ω (componentTest j (projectTest (N := 2) j (f i))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
