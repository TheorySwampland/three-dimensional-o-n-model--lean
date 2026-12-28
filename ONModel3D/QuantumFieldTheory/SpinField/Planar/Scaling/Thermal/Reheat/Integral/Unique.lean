module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel

/-! The even separated kernels distinguish any two laws of the
heated family. In particular the selected temperature or the mesh
need not be common to the two realizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {η c C : ℝ} {n : ℕ}
    {f : Fin n → RealTest}

def Same (P Q : FieldLaw 2) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ (l : Fin n → Fin 2) (x : Config 2 n),
    Function.Injective x → Equator.Magnetic.kernel P n l x = Equator.Magnetic.kernel Q n l x

theorem family (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hP : P ∈ Reheat.family S) (l : Fin n → Fin 2)
    (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    RealWord P l f = integrate (Equator.Magnetic.kernel P n l) f := by
  obtain ⟨_,_,_,h⟩ := hP
  exact (represent h hS hg hη hc hC l hf).2

theorem Same.evenTests (a : Same P Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ Reheat.family S) (hQ : Q ∈ Reheat.family S) : Axis.EvenTests P Q := by
  intro n hn he l f hf
  rw [family hS hg hη hc hC hP l hf,family hS hg hη hc hC hQ l hf]
  apply integral_congr_ae
  filter_upwards [ae_injective_config n] with x hx
  rw [a n hn he l x hx]

theorem Same.eq (a : Same P Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ Reheat.family S) (hQ : Q ∈ Reheat.family S) : P = Q := by
  have he := a.evenTests hS hg hη hc hC hP hQ
  obtain ⟨_,_,_,hp⟩ := hP
  obtain ⟨_,_,_,hq⟩ := hQ
  exact he.eq hS hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
