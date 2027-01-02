module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A product of singleton point masses reads precisely the graph of
the full ordered tuple. Its parent support is the entire terminal mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow Filter MeasureTheory
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open QFTInfra.Foundation (Point Config)
open Pressure.Convolution (read lift project Symmetric inventory)
open Atlas (Cell Resolution embed embed_norm)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} (M : Model F) {n m : ℕ} {r A : ℝ}
    (c : Fin n → Fin 2) (x : Config 2 n)
    (s : Resolution) (l : ℕ) (e : Fin n → Cell (s.width l))

local notation "σ" => (1/(s.width l:ℝ))
local notation "τ" => (1/(m:ℝ))
local notation "y" => (legs c x (fun _ => tick M σ))

set_option maxHeartbeats 620000

theorem sum_one :
    inventory (legs c x (fun _ => tick M r)) = ∑ i, inventory (one M r (c i) (x i)) := by
  funext u
  rw [Finset.sum_apply]
  change (∑ i : Fin n, if (Sum.inl (0,tick M r,c i),embed (x i)) = u then 1 else 0) = _
  refine sum_congr rfl fun i _ => ?_
  change _ = (∑ _ : Fin 1, if (Sum.inl (0,tick M r,c i),embed (x i)) = u then 1 else 0)
  rw [Fintype.sum_unique]

theorem join_one (hr : 0 < r) (t : ℝ) :
    (∏ i, lift M hr t (M.raw r (one M r (c i) (x i)))) =
      project M t (M.raw t (legs c x (fun _ => tick M r))) := by
  obtain ⟨g,he,hg⟩ := Convolution.product_raw M t univ (fun i => one M r (c i) (x i))
  simp_rw [Convolution.lift_raw_eq]
  rw [← hg]
  exact Convolution.atom_eq M t (he.trans (sum_one M c x).symm)

theorem scalar_one (hr : 0 < r) (t : ℝ) (a : Fin n → ℝ) :
    (∏ i, lift M hr t (a i • M.raw r (one M r (c i) (x i)))) =
      (∏ i, a i) • project M t (M.raw t (legs c x (fun _ => tick M r))) := by
  simp_rw [map_smul,Algebra.smul_def]
  rw [prod_mul_distrib,← map_prod,join_one]

theorem supported (hm : 0 < m) (hm' : m ≤ s.width l) (hM : 5 ≤ M.radius)
    (hA : 16 ≤ A) (he : Separated A e)
    (h : ∀ i, localWeight s l (e i) (x i) ≠ 0) :
    M.Valid (Cell.center (n := m)) τ univ (y) := by
  have hσ : 0 < σ := div_pos zero_lt_one (Nat.cast_pos.mpr (s.width_pos l))
  have ht : σ ≤ τ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm')
  have hu : τ ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
    (by rw [one_mul]; exact_mod_cast hm)
  have hh := tick_upper M hσ
  refine valid (fun _ => tick_power M σ) (fun _ => ?_) ?_ (fun i => ?_)
  · linarith only [ht,hu,hh]
  · intro i j hij
    have h₁ := local_near s l (h i)
    have h₂ := local_near s l (h j)
    have h₃ : A/(s.width l:ℝ) < dist (e i).center (e j).center := he hij
    have hb : 16*σ ≤ A/(s.width l:ℝ) := by
      rw [div_eq_mul_one_div A]
      exact mul_le_mul_of_nonneg_right hA hσ.le
    rw [Resolution.fine,div_eq_mul_one_div] at h₁ h₂
    rw [dist_comm] at h₁
    change M.guard*(tick M σ).val + M.guard*(tick M σ).val <
      dist (embed (x i)) (embed (x j))
    linarith only [h₁,h₂,h₃,hb,hh,hσ,dist_triangle (e i).center (embed (x i)) (e j).center,
      dist_triangle (embed (x i)) (embed (x j)) (e j).center]
  obtain ⟨u,h₁⟩ := Atlas.cover hm (embed_norm (x i))
  refine ⟨u,mem_univ _,?_⟩
  rw [Atlas.gap,show 1/(2*(m:ℝ)) = τ/2 by ring] at h₁
  linarith only [hh,ht,h₁,mul_le_mul_of_nonneg_right hM (hσ.le.trans ht),hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
