module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In a compact family of units the normalized band response
vanishes with its central radius. The aperture correction is made
small independently by increasing the depth of the visit. -/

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

variable {η : ℝ}

def cost (D K C : ℝ) := K*factor D*(D*D*(1+D)*(1+D))^C

theorem norm_short (hb : 0 < B) (hr : 1 ≤ R)
    (hu : D⁻¹ ≤ B) (hj : ∀ z, J z ≠ 0 → ‖F.position z‖ ≤ (D*R)⁻¹) :
    ∀ z, J z ≠ 0 → ‖(Unit.frame F B).position z‖ ≤ R⁻¹ := by
  intro z hz
  have hh := hj z hz
  rw [Unit.norm_position hb,mul_inv] at hh
  exact (mul_le_mul_iff_right₀ hb).mp (hh.trans
    (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr (zero_le_one.trans hr))))

theorem depth_cost (h : Range B ρ L c x m) (hc : 1 ≤ C)
    (hd : 1 ≤ D) (hρ : D⁻¹ ≤ ρ) (hl : L ≤ D) (hh : ‖c‖ ≤ D) (hx : ‖x‖ ≤ D) :
    (ρ⁻¹*L*depth c*depth x)^C ≤ (D*D*(1+D)*(1+D))^C := by
  have hD := zero_lt_one.trans_le hd
  have h₁ := h.unit.1
  have h₂ := zero_lt_one.trans_le h.size
  have h₃ := depth_pos c
  have h₄ := depth_pos x
  have hi := (inv_le_comm₀ h₁ hD).mpr hρ
  exact rpow_le_rpow (by positivity) (mul_le_mul
    (mul_le_mul (mul_le_mul hi hl h₂.le hD.le) (add_le_add le_rfl hh)
      h₃.le (by positivity)) (add_le_add le_rfl hx) h₄.le (by positivity))
      (zero_le_one.trans hc)

theorem short (h : Report F r M a P ε C K n) (hp : 0 < P) (hp' : 4*P ≤ 1)
    (hc : 1 ≤ C) (hK : 1 ≤ K) (hd : 1 ≤ D) (hr : 1 ≤ R)
    (h₁ : cost D K C*R^(-ε) ≤ η/2)
    (h₂ : exp (-(exponent n ε*margin r M)) ≤ η/2)
    (d : Range B ρ L c x (margin r M)) (hu : B ∈ Icc D⁻¹ D)
    (hρ : D⁻¹ ≤ ρ) (hl : L ≤ D) (hh : ‖c‖ ≤ D) (hx : ‖x‖ ≤ D)
    (s : Shape B ρ L c ω) (hg : Test B x g) (hj : Suitable F B c J)
    (hz : ∀ z, J z ≠ 0 → ‖F.position z‖ ≤ (D*R)⁻¹) (i : Fin 3) :
    |readWeighted F (band r M) ω g J i| ≤ η*a^2 := by
  have hs := h.charge B _ _ _ _ d ω g s hg J (suitable_bound hj) i
  have hq := ((h.packet B d.positive d.small _ _ _ _ d.normalize _ _
    (s.normalize d) (hg.normalize d.positive)).1 J (Unit.suitable d.positive c hj) i).2 R hr
      (norm_short d.positive hr hu.1 hz)
  rw [Unit.weighted d.positive,mul_assoc (K*_)] at hq
  have hR := zero_lt_one.trans_le hr
  have hD := zero_lt_one.trans_le hd
  have hk := zero_lt_one.trans_le hK
  have hm := depth_cost d hc hd hρ hl hh hx
  have ht := hq.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (rpow_nonneg hR.le _)) (by positivity))
  have he := compact hp hp' hK d.positive hu (by positivity) ht
  refine (error_add hs he).trans ?_
  unfold cost at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
