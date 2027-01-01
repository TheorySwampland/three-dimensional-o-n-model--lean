module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ready
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix a distance threshold first, then choose the size of the power spent on interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {γ Z T N Q P : ℝ}

def reach (C : ℝ) := 100*C+100
def gate (K C L : ℝ) (c : Point 2) := 4*K*(L*depth c)^reach C
def portion (C β : ℝ) := β/((reach C+1)*C*100)

structure Scale (K C p β ρ L : ℝ) (c x : Point 2) : Prop where
  amp : 1 ≤ K
  cost : 1 ≤ C
  small : p ≤ 1/32000
  size : β ∈ Ioc (0:ℝ) (1/2)
  ratio : ρ ∈ Ioc (0:ℝ) 1
  width : 1 ≤ L

namespace Scale

variable (h : Scale K C p β ρ L c x)
include h

theorem product : 1 ≤ L*depth c := one_le_mul_of_one_le_of_one_le h.width (depth_one _)

theorem threshold : 1 ≤ reach C := by unfold reach; linarith only [h.cost]

theorem fraction :
    0 < portion C β ∧ portion C β ≤ 1 ∧ C*portion C β ≤ 1/100 ∧
      (reach C+1)*C*portion C β ≤ β/2 := by
  have hc := h.cost
  have ht := h.threshold
  have hb := h.size.1
  have hi : (reach C+1)*C*portion C β = β/100 := by unfold portion; field_simp
  have hp : 0 < portion C β := by unfold portion; positivity
  have hu := le_mul_of_one_le_left (show 0 ≤ C*portion C β by positivity)
    (by linarith only [ht] : 1 ≤ reach C+1)
  have hv := le_mul_of_one_le_left hp.le hc
  exact ⟨hp,by linarith only [hu,hv,hi,h.size.2],by linarith only [hu,hi,h.size.2],
    by linarith only [hi,hb]⟩

theorem cutoff : medium K C L c ≤ gate K C L c := by
  have hk := h.amp
  have hp := h.product
  exact mul_le_mul (by linarith only [hk] : K ≤ 4*K)
    (rpow_le_rpow_of_exponent_le hp (by unfold reach; linarith only [h.cost] : C ≤ reach C))
    (by positivity) (by positivity)

theorem center : 2*depth c ≤ gate K C L c := by
  have hk := h.amp
  have hw := h.width
  have hp := depth_pos c
  have he : L*depth c ≤ (L*depth c)^reach C :=
    (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le h.product h.threshold)
  exact mul_le_mul (by linarith only [hk] : 2 ≤ 4*K)
    ((le_mul_of_one_le_left hp.le hw).trans he) hp.le (by positivity)

end Scale
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
