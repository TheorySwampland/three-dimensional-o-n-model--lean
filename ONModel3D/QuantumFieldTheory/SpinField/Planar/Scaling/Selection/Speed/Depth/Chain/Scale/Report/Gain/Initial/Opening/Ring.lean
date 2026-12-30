module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Power

/-! A covered annulus and the corresponding reflection
comparison yield a washing round at every scheduled threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Meet.Reading (record)
open Filter MeasureTheory Reference
open Real
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : ℕ → Letters A} {n K k M z J a : ℕ} {d x τ N C y v ε γ : ℝ}

def later (p : ℕ → Letters A) (i : ℕ) := fun j => p (i+j)

def Band (p q : ℕ → Letters A) (n K M : ℕ) (d y v ε C : ℝ) (J : ℕ) : Prop :=
  ∃ (N : ℝ) (k : ℕ), Cover p q n K
    (record (p 0) (q 0) (box (outer d y v) \ box (inner d y))) N
    (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k ∧
    N ≤ C*(1-log d)^J*d^(-(2*y+v)) ∧ (k:ℝ) ≤ C*(1-log d)^J*d^(-(ε/2))

def Cleared (p q : Letters A) (M : ℕ) (d y v ε : ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → τ+ε ≤ y/10 →
    Thin p q (inner d y) (outer d y v)
      (ringEvent p q (inner d y) (outer d y v) (d^(τ+ε)/4)) (d^τ/2) (d^(5*(M:ℝ)))

variable {D : ℝ} {m : ℕ}

theorem rounds (g : Geometry γ y v) (h : Orders γ y M m ε)
    (hC : 1 ≤ C) (hD : C ≤ D) (J : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ (p q : ℕ → Letters A) (i n K : ℕ),
      Band (later p i) (later q i) n K M d y v ε C J →
      Cleared (p i) (q i) M d y v ε →
      ∀ t < m, Round p q d y v D (exponent γ y+2*ε*(t:ℝ)) ε n
        (inner d y) (outer d y v) K M i := by
  have hd₁ := hC.trans hD
  obtain ⟨δ,hδ,hδ',hu⟩ := Gain.round (J := J) g.positive g.quarter g.narrow h.loss hd₁ h.order
  filter_upwards [Trace.close_to_zero hδ] with d hd p q i n K hb ht t htm
  obtain ⟨N,k,hcover,hN,hk⟩ := hb
  obtain ⟨h₀,h₁⟩ := g.threshold h htm
  have hh := ht _ h₀ h₁
  have hw : C*(1-log d)^J ≤ D*(1-log d)^J :=
    mul_le_mul_of_nonneg_right hD
      (pow_nonneg (zero_le_one.trans (Trace.log_large hd.1 (hd.2.le.trans hδ'))) _)
  exact hu d hd.1 hd.2.le _ h₀ h₁ p q i n _ _ K k N _ _
    (hN.trans (mul_le_mul_of_nonneg_right hw (rpow_nonneg hd.1.le _)))
    (hk.trans (mul_le_mul_of_nonneg_right hw (rpow_nonneg hd.1.le _)))
    hcover hh le_rfl (le_mul_of_one_le_left (rpow_nonneg hd.1.le _) hd₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
