module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Norm
import Mathlib.Tactic.Positivity

/-! The centered quarter vector of any magnetic state contracts at
the reflected rate under restriction to a smaller disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

open Set Metric
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Reservoir (Charts)
variable {M : Set ℂ → VonNeumannAlgebra H} {U : Motion H}
    {p : ℂ} {s q l : ℝ}

theorem reduces (f : Charts M Ω U K q) (p : ℂ) (hl : 0 < l)
    (u : Cyclic (M (ball p l)) Ω) (v : Cyclic (M (ball p l)).commutant Ω) :
    Reduces u v K := by
  obtain ⟨_,c,_,_,_,T,hT,⟨g⟩⟩ := f.all p l hl
  rw [hT,← g.base.sector]
  exact (Scalar.angles g.base.angular c).preserves

theorem gain (f : Charts M Ω U K q) (hl : 0 < l) (hs : s ∈ Ioc (0:ℝ) 1)
    (hi : M (ball p (s*l)) ≤ M (ball p l))
    (r : Cyclic (M (ball p (s*l))) Ω) (t : Cyclic (M (ball p (s*l))).commutant Ω)
    (u : Cyclic (M (ball p l)) Ω) (v : Cyclic (M (ball p l)).commutant Ω) (ha : a ∈ K) :
    ‖restrict hi r t u v (Scalar.center Ω U a)‖ ≤ ‖Scalar.center Ω U a‖ * s^q := by
  obtain ⟨_,_,_,_,_,T,hT,⟨g⟩⟩ := f.all p l hl
  rw [hT,← g.base.sector] at ha
  have hm := Scalar.map_generated (Scalar.center Ω U)
    (K := Gap.initial g.samples) isClosed_closure g.contains ha
  refine size (r := r) (t := t) (by have := hs.1; positivity) (fun Y hy => ?_)
  rw [← inner_conj_symm,← Nest.read hi r t u v _ Y hy,Complex.norm_conj,← Complex.norm_conj,
    inner_conj_symm]
  exact Pass.reading g f.seamless hs hl hm hy r t

theorem local_gain [K.HasOrthogonalProjection] (f : Charts M Ω U K q)
    (hb : Reduces u v K) (hl : 0 < l) (hs : s ∈ Ioc (0:ℝ) 1)
    (hi : M (ball p l) ≤ B) (hj : M (ball p (s*l)) ≤ B)
    (r : Cyclic (M (ball p (s*l))) Ω) (t : Cyclic (M (ball p (s*l))).commutant Ω)
    (hU : conjugate U B = B) (ha : a ∈ K) :
    ‖restrict hj r t u v (Scalar.center Ω U a)‖ ≤ ‖Scalar.center Ω U a‖ * s^q := by
  obtain ⟨_,_,_,_,_,_,_,⟨g⟩⟩ := f.all p l hl
  have h : M (ball p (s*l)) ≤ M (ball p l) :=
    f.seamless.planar.isotone (ball_subset_ball (mul_le_of_le_one_left hl.le hs.2))
  have hk := sector hi (reduces f p hl g.base.cyclic g.base.dual) hb ha
  have hw := gain f hl hs h r t g.base.cyclic g.base.dual hk
  rw [← center hi g.base.cyclic g.base.dual u v hU (f.motion _) f.fixed,compose] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (contract ..) (Real.rpow_nonneg hs.1.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
