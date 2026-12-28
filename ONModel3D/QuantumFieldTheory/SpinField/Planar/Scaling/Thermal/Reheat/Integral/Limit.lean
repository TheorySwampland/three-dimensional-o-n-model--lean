module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The separated magnetic kernel represents all compact moments.
Even a test whose factors all agree needs no additional measure
on a coincidence locus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate)
open Length (Band)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {n : ℕ}
    {a z : ℕ → Spacing} {b : ℕ → Band} {f : Fin n → RealTest}

theorem pointwise (h : Realization S b a z P) (hS : IsRawField S)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (x : Config 2 n) (hx : Function.Injective x) :
    Tendsto (fun i => sample (b i) (a i) (z i) l x * tests (a i) f x)
      atTop (𝓝 (Equator.Magnetic.kernel P n l x * ∏ j, f j (x j))) := by
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine
  have ht := h.moving hS l hx (x := fun i => Collision.cell (a i) ∘ x)
    (tendsto_pi_nhds.mpr fun j => (Collision.tendsto_rounded (x j)).comp ha)
  refine ht.mul (tendsto_finsetProd Finset.univ fun j _ => ?_)
  exact ((f j).continuous.tendsto (x j)).comp
    ((Collision.tendsto_rounded _).comp ha)

theorem represent (h : Realization S b a z P) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (l : Fin n → Fin 2) (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    Integrable (fun x => Equator.Magnetic.kernel P n l x * ∏ j, f j (x j)) ∧
      RealWord P l f = integrate (Equator.Magnetic.kernel P n l) f := by
  let F (i : ℕ) (x : Config 2 n) := sample (b i) (a i) (z i) l x * tests (a i) f x
  let G (x : Config 2 n) := Equator.Magnetic.kernel P n l x * ∏ j, f j (x j)
  have ht : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) atTop (𝓝 (G x)) :=
    (ae_injective_config n).mono (pointwise h hS l f)
  obtain ⟨D,hD,hd⟩ := dominated h hS hg hη hc hC hf
  have ha := Tendsto.eventually_le_const zero_lt_one h.fine
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (F i) volume :=
    ha.mono fun i hi => (row hS (b i) hi (z i) l f).1.aestronglyMeasurable
  have he : ∀ᶠ i in atTop, ∀ᵐ x ∂volume, ‖F i x‖ ≤ D x :=
    hd.mono fun i hi => (ae_injective_config n).mono (hi l)
  constructor
  · obtain ⟨k,hk⟩ := eventually_atTop.mp hm
    have hu : Tendsto (fun j : ℕ => j+k) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_right j k) tendsto_id
    refine hD.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun j => F (j+k)) (fun j => hk _ (Nat.le_add_left _ _))
      (ht.mono fun _ hx => hx.comp hu)) ?_
    filter_upwards [ae_injective_config n] with x hx
    exact le_of_tendsto (pointwise h hS l f x hx).norm (hd.mono fun _ hi => hi l x hx)
  have hu := tendsto_integral_filter_of_dominated_convergence D hm he hD ht
  have hv := (h.field.2 n (fun i => componentTest (l i) (f i))).2.2
  exact tendsto_nhds_unique_of_eventuallyEq hv hu (ha.mono fun i hi => (row hS (b i) hi (z i) l f).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
