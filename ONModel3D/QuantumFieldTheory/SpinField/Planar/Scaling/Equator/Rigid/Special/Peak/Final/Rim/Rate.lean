module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The probe aperture and the radius of the field are
ordered before the curvature window is selected. The same
inequalities used for the spatial exchange pay for this shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource Pricing)
open Source.Representation
open Source.Lattice (siteAt)
variable {B C D K : ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {δ d δ₀ γ C₀ V L J : ℝ}
open Peak (Sample)
open Optics (Moderate)

variable {m f q a x : ℝ}

theorem absorb (p₀ : Rate.Scale L 1 1 M a f q m m x)
    (hv : 1 ≤ V) (hh : loss B (exp m) J ≤ exp (L*m)) :
    V/exp a + loss B (exp m) J * exp f^(-(1/4:ℝ)) ≤ (V+1)*exp (-(2*x)) := by
  have he : -a ≤ -(2*x) := by
    linarith only [p₀.deep,p₀.rate,p₀.base,p₀.sensor,p₀.field]
  rw [add_mul,one_mul,div_eq_mul_inv,← exp_neg]
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (zero_le_one.trans hv)) ?_
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ exp f^(-(1/4:ℝ)))).trans ?_
  rw [← exp_mul,← exp_add,exp_le_exp]
  linarith only [p₀.deep,p₀.rate,p₀.base,p₀.sensor,p₀.optical]

open Construction.Response.Cell (cube)

theorem ready (p₀ : Rate.Scale L 1 1 M a f q m m x) (hb : Optics.Constants F.ν B)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Peak.Exchange.band x)
    (hw : Boundary.Shell w (exp m)) (hl : 8000000 ≤ w.f)
    (hy : ‖c‖ ≤ 1) :
    Data F w B (exp m) (exp (-q)) t s c := by
  have hm : 0 ≤ m := by linarith only [p₀.deep]
  have he := one_le_exp hm
  have hp := (exp_pos _).trans_le hs.1
  have h₁ := exp_le_exp.mpr p₀.rate
  have h₂ : s⁻¹ ≤ exp m :=
    (inv_le_comm₀ hp (exp_pos _)).mpr (by rw [← exp_neg]; exact (exp_le_exp.mpr (neg_le_neg p₀.rate)).trans hs.1)
  have h₃ : exp t ≤ exp 1 * exp m^3 := (exp_le_exp.mpr ht.2).trans
    (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ he))
  refine ⟨hb,⟨⟨he,hp,hs.2.trans h₁,h₂⟩,ht.1,h₃,hy.trans he⟩,hw,hl,
    ⟨p₀.small.1.1,p₀.small.1.2.trans (by norm_num)⟩,?_,hy⟩
  rw [← exp_add,exp_le_one_iff]
  linarith only [ht.2,p₀.deep,p₀.base]

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
