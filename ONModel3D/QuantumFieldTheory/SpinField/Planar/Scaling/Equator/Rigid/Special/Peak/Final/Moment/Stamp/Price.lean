module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer all three moment bounds with the same constant. The
second-aperture error is measured before changing the unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U V X Z : ℝ}

theorem transfer (h : Range B ρ L c x d) (he : 0 < ε) (hp : 0 < P)
    (hk : 4*P ≤ κ) (hc : 1 ≤ C) (hK : 1 ≤ K) (hX : floor d ε n ≤ X)
    (hU : |U-V| ≤ exp (-(exponent n ε*d))*a^2)
    (hV : |B^2*U| ≤ K*scale (Unit.total a B P) 1 ρ L 1 C * X) :
    |V| ≤ (2*K+1)*scale a B ρ L κ C * X := by
  have hb := h.positive
  have hx : 0 ≤ X := (exp_pos _).le.trans hX
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hV
  have hu : |U| ≤ 2*K*scale a B ρ L κ C * X := by
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hb)]
    exact hV.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (scale_upper h hp hk hc _) (zero_le_one.trans hK)) hx).trans_eq (by ring))
  rw [abs_sub_comm] at hU
  exact (show |V| ≤ |V-U|+|U| by simpa only [sub_add_cancel] using abs_add_le (V-U) U).trans
    ((add_le_add (hU.trans (lower h he hp hk hc hX _)) hu).trans_eq (by ring))

theorem price (h : Range B ρ L c x d) (he : 0 < ε) (hp : 0 < P)
    (hk : 4*P ≤ κ) (hc : 1 ≤ C) (hK : 1 ≤ K)
    (hU : |U-V| ≤ exp (-(exponent n ε*d))*a^2)
    (hV : Price n C K ε 1 (Unit.total a B P) 1 ρ L c x (B^2*U)) :
    Price n C (2*K+1) ε κ a B ρ L c x V := by
  obtain ⟨h₁,h₂,h₃⟩ := hV
  refine ⟨transfer h he hp hk hc hK (floor_center h he n) hU h₁,?_,?_⟩
  · rw [mul_assoc _ ((depth c)^C)] at h₂ ⊢
    exact transfer h he hp hk hc hK (floor_sensor h he hc n) hU h₂
  intro hρ hy
  have hv := h₃ hρ hy
  rw [mul_div_assoc] at hv ⊢
  exact transfer h he hp hk hc hK (floor_truncated h he hc n) hU hv

theorem suitable_bound (hj : Suitable F B c J) : ∀ z, |J z| ≤ 1 :=
  hj.elim (fun h => h.bound) (fun h z => (h z).trans (min_le_left ..))

variable (h : Report F r M a P ε C K n)
include h

theorem weighted (he : 0 < ε) (hp : 0 < P) (hk : 4*P ≤ κ)
    (hc : 1 ≤ C) (hK : 1 ≤ K)
    (d : Range B ρ L c x (margin r M)) (s : Shape B ρ L c ω)
    (hg : Test B x g) (hj : Suitable F B c J) (i : Fin 3) :
    Price n C (2*K+1) ε κ a B ρ L c x (readWeighted F (band r M) ω g J i) := by
  have hu := h.charge B _ _ _ _ d ω g s hg J (suitable_bound hj) i
  have hv := ((h.packet B d.positive d.small _ _ _ _ d.normalize _ _
    (s.normalize d) (hg.normalize d.positive)).1 J (Unit.suitable d.positive c hj) i).1
  rw [Unit.weighted d.positive] at hv
  exact price d he hp hk hc hK hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
