module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Label

/-! Labelled site moments and normalized harmonic words in a free
row at an arbitrary positive inverse temperature up to the threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision (State siteMoment siteMoment_re)
open NonGaussian NonGaussian.Bridge.Arm Harmonic

variable {ν : State}

theorem siteMoment_real (hν : Active ν) (p n : List Site) :
    siteMoment ν p n = ((siteMoment ν p n).re : ℂ) :=
  Newton.Reconstruction.siteMoment_real hν p n

theorem siteMoment_nonneg (hν : Active ν) (p n : List Site) :
    0 ≤ (siteMoment ν p n).re :=
  Newton.Reconstruction.siteMoment_nonneg hν p n

theorem siteMoment_symm (hν : Active ν) (p n : List Site) :
    siteMoment ν p n = siteMoment ν n p := by
  rw [hν.siteMoment_real p n, hν.siteMoment_real n p, siteMoment_re, siteMoment_re,
    ← readCharge_inv ν (labels p / labels n), inv_div]

theorem siteMoment_singleton (hν : Active ν) (a b : Site) :
    siteMoment ν [a] [b] = (twoPoint ν (a - b) : ℂ) :=
  Newton.Reconstruction.siteMoment_singleton hν a b

theorem siteMoment_remove (hν : Active ν) (a : Site) (p n : List Site) :
    (siteMoment ν (a :: p) n).re ≤
      (n.map fun b => twoPoint ν (a - b) * (siteMoment ν p (n.erase b)).re).sum :=
  Newton.Reconstruction.siteMoment_remove hν a p n

theorem siteMoment_unbalanced (hν : Active ν) {p n : List Site} (hne : p.length ≠ n.length) :
    siteMoment ν p n = 0 :=
  Newton.Reconstruction.siteMoment_unbalanced hν hne

variable {ι : Type} [Fintype ι]

theorem norm_pos (hν : Active ν) (R : ℕ) (q : ι → Label) : 0 < Harmonic.norm ν R q :=
  Finset.prod_pos fun _ _ => Label.unit_pos _ (Real.sqrt_pos_of_pos (hν.axial_pos _))
    (hν.amplitude_pos _)

theorem kernel_nonneg (hν : Active ν) (R : ℕ) (q : ι → Label) (x : ι → Site) :
    0 ≤ Harmonic.kernel ν R q x :=
  div_nonneg (hν.corr_nonneg _) (hν.norm_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
