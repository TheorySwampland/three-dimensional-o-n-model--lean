module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Sample
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! All terminal paths use the same radial derivative test. Their
affine parametrizations have speed at most one, so neither the error
allowance nor the sum of absolute coefficients increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Heat Set

variable {m : ℕ} {r a U A d e P R B L E : ℝ} {c X Y : Fin m → ℝ}

theorem scaled_jet (h : Jet m c X Y U A d e P R B L E) (ha : |a| ≤ 1) :
    Jet m (fun i => c i * a) X Y U A (d*a) (e*a) P R B L E := by
  have he {w : ℝ} {Z : Fin m → ℝ} (hw : |w - ∑ i, c i * Z i| ≤ R) :
      |w*a - ∑ i, c i*a*Z i| ≤ R := by
    rw [show (∑ i, c i*a*Z i) = (∑ i, c i * Z i) * a by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hw
  refine ⟨h.size,?_,he h.first,he h.second,h.test,h.remainder⟩
  refine le_trans ?_ h.cost
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ha

def route (r u : ℝ) : ℝ := 1 + u * (r-1)

theorem route_zero (r : ℝ) : route r 0 = 1 := by simp [route]

theorem route_one (r : ℝ) : route r 1 = r := by simp [route]

theorem route_mem (hr : r ≤ 1) (ha : a ≤ r) :
    MapsTo (route r) (Icc (0:ℝ) 1) (Icc a 1) := by
  intro u hu
  unfold route
  constructor <;> nlinarith only [hr,ha,hu.1,hu.2]

def Derivative (U A : ℝ → ℝ) (a B L E : ℝ) (m : ℕ) : Prop :=
  ∀ u ∈ Icc a 1, ∃ d e c X Y P R,
    HasDerivWithinAt U d (Icc a 1) u ∧ HasDerivWithinAt A e (Icc a 1) u ∧
    Jet m c X Y (U u) (A u) d e P R B L E

theorem Derivative.along {U A : ℝ → ℝ} (h : Derivative U A a B L E m)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : a ≤ r) :
    Derivative (U ∘ route r) (A ∘ route r) 0 B L E m := by
  intro u hu
  have hm := route_mem hr.2 ha
  obtain ⟨d,e,c,X,Y,P,R,hd,he,hj⟩ := h _ (hm hu)
  have hf : HasDerivWithinAt (route r) (r-1) (Icc (0:ℝ) 1) u := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' u).mul_const (r-1)).const_add 1).hasDerivWithinAt (s := Icc 0 1)
  have hb : |r-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [hr.1,hr.2])
  exact ⟨_,_,_,_,_,_,_,hd.comp u hf hm,he.comp u hf hm,scaled_jet hj hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
