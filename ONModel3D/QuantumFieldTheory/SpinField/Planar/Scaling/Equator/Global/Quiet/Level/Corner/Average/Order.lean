module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded reading depending monotonically on the whole polar graph.
After the radius average its variation is uniformly Lipschitz in the
profile, even when the original reading has jumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {f g u v : C(Circle, ℝ)}

/-- The profile argument includes the base radius. -/
structure OrderedLayer (ρ : ℝ → C(Circle, ℝ) → ℝ) (B : ℝ) : Prop where
  order : ∀ {r s : ℝ} {f g : C(Circle, ℝ)}, (∀ z, r + f z ≤ s + g z) → ρ r f ≤ ρ s g
  nonneg : ∀ r f, 0 ≤ ρ r f
  bound : ∀ r f, ρ r f ≤ B

theorem OrderedLayer.rising (l : OrderedLayer ρ B) (f : C(Circle, ℝ)) :
    Rising (fun r => ρ r f) B :=
  ⟨fun _ _ h => l.order fun _ => add_le_add h le_rfl,
    fun r => l.nonneg r f,fun r => l.bound r f⟩

theorem OrderedLayer.pos (l : OrderedLayer ρ B) : 0 ≤ B :=
  (l.nonneg 0 0).trans (l.bound 0 0)

theorem OrderedLayer.shift (l : OrderedLayer ρ B) (r c : ℝ) (f : C(Circle, ℝ)) :
    ρ r (f + ContinuousMap.const _ c) = ρ (r+c) f := by
  have he (z : Circle) : r + (f + ContinuousMap.const Circle c) z = r+c+f z := by
    rw [ContinuousMap.add_apply,ContinuousMap.const_apply]
    ring
  exact le_antisymm (l.order fun z => (he z).le) (l.order fun z => (he z).ge)

theorem OrderedLayer.variation_eq (l : OrderedLayer ρ B) (w : Window η a b K)
    (h : ℝ) (f : C(Circle, ℝ)) :
    variation ρ η h f = h⁻¹ * (avg η (fun r => ρ r (h • f)) - avg η (fun r => ρ r 0)) := by
  rw [variation,avg,avg,← integral_sub (w.integrable (l.rising _).mono)
    (w.integrable (l.rising _).mono)]
  simp only [mul_sub]

theorem OrderedLayer.mono (l : OrderedLayer ρ B) (w : Window η a b K) (hh : 0 < h)
    (hle : ∀ r ∈ Ioo a b, ρ r (h • f) ≤ ρ r (h • g)) :
    variation ρ η h f ≤ variation ρ η h g := by
  rw [l.variation_eq w,l.variation_eq w]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (w.mono (l.rising _).mono (l.rising _).mono hle) _) (inv_nonneg.mpr hh.le)

theorem OrderedLayer.compare (l : OrderedLayer ρ B) (w : Window η a b K) (hh : 0 < h)
    (he : 0 ≤ ε) (hfg : ∀ z, f z ≤ g z + ε) :
    variation ρ η h f ≤ variation ρ η h g + K*B*ε := by
  have hs := w.shift (l.rising (h • g)).mono (l.rising (h • g)).nonneg
    (l.rising (h • g)).bound (mul_nonneg hh.le he)
  have ht := w.mono (l.rising (h • f)).mono (mono_shift (l.rising (h • g)).mono (h*ε)) (by
    intro r _
    refine l.order fun z => ?_
    change r+h*f z ≤ r+h*ε+h*g z
    linarith only [mul_le_mul_of_nonneg_left (hfg z) hh.le])
  rw [l.variation_eq w,l.variation_eq w,inv_mul_le_iff₀ hh,mul_add,mul_inv_cancel_left₀ hh.ne']
  linarith only [hs,ht]

theorem OrderedLayer.mono_profile (l : OrderedLayer ρ B) (w : Window η a b K) (hh : 0 < h)
    (hle : f ≤ g) : variation ρ η h f ≤ variation ρ η h g :=
  l.mono w hh fun _ _ => l.order fun z => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hle z) hh.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
