module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match a selected probe to a fine label and to an exterior site. The estimates include empty arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius
open Network Network.Volume
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {I J T : Type} {κ : I → Type} {H : ℝ}
    {y : ∀ i, κ i → Point 2} {s : ∀ i, κ i → ℝ}
    {z : J → Point 2} {a : J → ℝ} {p : T → Spot}

def Reaches (y : ∀ i, κ i → Point 2) (s : ∀ i, κ i → ℝ)
    (z : J → Point 2) (a : J → ℝ) (H : ℝ) (q : Spot) : Prop :=
  (∃ i k, s i k ≤ H*q.R ∧ radius (q.y-y i k) ≤ H*q.R) ∧
  ∃ j, q.R ≤ H*a j ∧ radius (q.y-z j) ≤ H*a j

theorem Reaches.covered (h : ∀ t, Reaches y s z a H (p t)) :
    SiteData.Cost.Covered (fun t => (p t).y) (fun t => (p t).R) (labels y) (labels s) H := by
  intro t
  obtain ⟨i,k,hi,hk⟩ := (h t).1
  exact ⟨⟨i,k⟩,hi,hk⟩

theorem Reaches.diameter [Fintype J] (h : ∀ t, Reaches y s z a H (p t)) (hH : 0 ≤ H) :
    Volume.diameter (fun t => (p t).y) (fun t => (p t).R) ≤ (2*H+1) * Volume.diameter z a := by
  let D := Volume.diameter z a
  have hD : 0 ≤ D := diameter_nonneg z a
  have he (t : T) :
      ∃ j, (p t).R ≤ H*D ∧ dist (Network.Volume.center (p t).y) (Network.Volume.center (z j)) ≤ H*D := by
    obtain ⟨j,hj,ht⟩ := (h t).2
    have hm := mul_le_mul_of_nonneg_left (size_le z a j) hH
    exact ⟨j,hj.trans hm,(dist_center _ _).le.trans (ht.trans hm)⟩
  refine diameter_le _ _ (mul_nonneg (by positivity) hD) ?_ ?_
  · intro t
    obtain ⟨j,hj,_⟩ := he t
    exact hj.trans (mul_le_mul_of_nonneg_right (by linarith only [hH]) hD)
  intro t t'
  obtain ⟨j,_,hj⟩ := he t
  obtain ⟨k,_,hk⟩ := he t'
  have h' : dist (Network.Volume.center (z j)) (Network.Volume.center (z k)) ≤ D := (dist_center _ _).le.trans (distance_le _ _ j k)
  rw [← dist_center]
  refine (dist_triangle (Network.Volume.center (p t).y) (Network.Volume.center (z j)) _).trans ?_
  refine (add_le_add hj ((dist_triangle _ (Network.Volume.center (z k)) _).trans
    (add_le_add h' ((dist_comm _ _).le.trans hk)))).trans_eq ?_
  change H*D + (D + H*D) = (2*H+1)*D
  ring

theorem omega_enlarged [Fintype J] (ha : ∀ j, 0 < a j) (hH : 1 ≤ H) :
    omega z a (H*diameter z a) ≤ (1+8*unitVolume*Real.log H) * expense z a := by
  have hu := unitVolume_pos
  have hl := Real.log_nonneg hH
  have hℓ : 0 ≤ 8*unitVolume*Real.log H := by positivity
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [omega_empty]
    exact mul_nonneg (by positivity) (expense_nonneg z a)
  obtain ⟨j⟩ := hJ
  have hd := (ha j).trans_le (size_le z a j)
  have he := Flow.omega_beyond ha (distance_le z a) hd (le_mul_of_one_le_left hd.le hH)
  rw [mul_div_cancel_right₀ _ hd.ne'] at he
  have hm : 1 ≤ expense z a := le_trans (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩)
    (expense_large z a)
  rw [add_mul,one_mul]
  exact he.trans (add_le_add (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (le_mul_of_one_le_right hℓ hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
