module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Screen.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transverse barrier controls a longitudinal response to
removing any part of the source outside the screened ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen

open Critical Critical.Interaction Filter MeasureTheory Real Set NonGaussian
open Collision (Window State)
open QFTInfra.Foundation (Point)
open Ward (atField)
open Sphere.Probe (diff_window cluster_response)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ m δ ε C R s : ℝ} {a b f : RealTest}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

def Shields (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (δ R C : ℝ) : Prop :=
  ∀ a b f : RealTest, Window a → Window b → Window f → (∀ x, a x ≤ b x) →
    (∀ x, 2 < ‖x‖ → f x = 0) → (∀ x, radius x ≤ R → δ ≤ b x) →
    (∀ x, radius x ≤ R → a x = b x) →
    |atField (reading hu b) (reading hu f) - atField (reading hu a) (reading hu f)| ≤
      C * ‖reading hu f‖ * ‖reading hu b‖

theorem price_mono (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (ha : Window a) (he : ∀ x, a x ≤ b x) :
    ‖reading hu a‖ ≤ ‖reading hu b‖ := by
  have hi := (hu 0 0 b b).1
  simp only [ite_true] at hi
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [reading_sq,reading_sq]
  exact energy_mono (fun x => (abs_of_nonneg (ha.2 x)).trans_le (he x)) hi

theorem shields {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)
    (hδ : 0 < δ) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop, Shields (Sphere.calibrate hν hS hp hQ hd).2.1
      δ R (B/R^k) := by
  let u₀ := (Sphere.calibrate hν hS hp hQ hd).2.1
  obtain ⟨_,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨B,hB,h₁⟩ := Sphere.Barrier.screen hν hS hp h hd hc hδ k
  refine ⟨B,hB,?_⟩
  filter_upwards [h₁,eventually_gt_atTop 0] with R hR hR'
  intro a b f ha hb hf he hs hl ht
  have hd' := diff_window ha hb he
  have h₂ := cluster_response hν hS hp hQ ha hd' hf
  rw [add_sub_cancel] at h₂
  have he' (x) (hx : radius x ≤ R) : (b-a) x = 0 := by
    rw [sub_apply,ht x hx,sub_self]
  have hn := price_mono u₀ hd' (b := b) (fun x => sub_le_self _ (ha.2 x))
  rw [← Ward.mean_reading u₀ b f,← Ward.mean_reading u₀ a f]
  erw [abs_of_nonneg h₂.1]
  exact h₂.2.1.trans ((hR hb hf hd' hs hl he').trans
    (mul_le_mul_of_nonneg_left hn (by positivity)))

theorem Shields.local_bound (h : Shields hu δ (m*s) C)
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hm : 0 < m) (hε : 0 < ε) (hfit : m*ε ≤ 2) (x : Point 2)
    (ha : Window a) (hb : Window b) (he : ∀ y, a y ≤ b y)
    (hl : ∀ y, radius (y-x) ≤ s → δ*m^(3-Δ) ≤ b y)
    (ht : ∀ y, radius (y-x) ≤ s → a y = b y) :
    |atField (reading hu b) (reading hu (Mean.sample hε x)) -
      atField (reading hu a) (reading hu (Mean.sample hε x))| ≤
      C * (ε^(-Δ) * ‖reading hu (Mean.sample one_pos 0)‖) * ‖reading hu b‖ := by
  have hf := Mean.sample_window hε x
  have h₁ := h _ _ _ (zoom_window Δ hm x ha) (zoom_window Δ hm x hb) (zoom_window Δ hm x hf)
    (fun y => by
      rw [zoom_apply,zoom_apply]
      exact mul_le_mul_of_nonneg_left (he _) (rpow_pos_of_pos hm _).le)
    (sample_support Δ hm hε hfit x)
    (fun y hy => by
      rw [zoom_apply]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl _ (local_radius hm x hy))
        (rpow_pos_of_pos hm _).le)
      rw [mul_left_comm,← rpow_add hm,sub_add_sub_cancel,sub_self,rpow_zero,mul_one])
    (fun y hy => by rw [zoom_apply,zoom_apply,ht _ (local_radius hm x hy)])
  rw [zoom_mean hu hc hm x hb hf,zoom_mean hu hc hm x ha hf] at h₁
  unfold zoom at h₁
  rw [price hu hc hm _ hf,price hu hc hm _ hb,sample_price hu hc] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen
end
