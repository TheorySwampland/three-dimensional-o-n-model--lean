module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Collect the inner and outer terms at fixed calibration constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter


variable {P Q I E k₀ k₁ k₂ : ℝ}


variable {t₀ : ℝ}

theorem complete (h : Selected S K₀ C₀ P Q I k₀ k₁ k₂ E T X)
    (m : Driver F S W M a q p D l b U η t₀ K L j K₀ C₀)
    (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hv : 0 < β)
    (hb : β ≤ S.η) (hx : 2*β ≤ δ) (he : 4*β ≤ ε)
    (v : One F W a B S.σ δ k₁ Q) (u : Direct F W a B S.σ δ k₀ P)
    (i : Joined F W a B S.σ ε k₂ I (2*T) P) :
    Complete F W a B S.σ β (multiplier S U K L β * X^6) (E*6) := by
  intro A hA c f ω hf hs hc H hy
  obtain ⟨ht,h₀,h₂⟩ := h.fee hA
  obtain ⟨hu,_,hh⟩ := h.size hA
  have h₃ := one_le_mul_of_one_le_of_one_le h.large (one_le_rpow hA (zero_le_one.trans h.degree))
  have h₄ : multiplier S U K L β * X^6 * A^(E*6) = multiplier S U K L β * (X*A^E)^6 := by
    rw [mul_pow (X : ℝ),← mul_assoc,← rpow_natCast (A^E),← rpow_mul (zero_le_one.trans hA)]
    norm_num

  rw [h₄]
  have hh₀ := multiplier_one (U := U) (K := K) S m.cost hv
  have h₅ : K₀*A^C₀ ≤ X*A^E :=
    lift hA h.order.2.2.2 (by linarith only [h.more.2.2.2.1,h.active]) (zero_le_one.trans h.large)
  exact bound m hy hf hs (h.pack hA hy.size hd v u i) hc hb hx he hA h₀ h₂ ht hh
    ((le_self_pow₀ h₃ (by norm_num : (6:ℕ) ≠ 0)).trans (le_mul_of_one_le_left
      (pow_nonneg (zero_le_one.trans h₃) _) hh₀)) (price S m.cost hv h₃ hu hh h₅)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
