module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The same smooth partition as in the source trial is used to remove
contacts between occupied cells. The removed weight vanishes outside
the explicitly estimated collision neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Finset
open Atlas (Cell Resolution)
open QFTInfra.Foundation (Point Config)
open scoped Classical

variable {n m : ℕ} {A α σ : ℝ} (s : Resolution) (N : ℕ)

def localWeight (i : Cell (s.width N)) (x : Point 2) :=
  (s.window N).χ ((Atlas.number _).symm i) x

theorem local_nonneg (i : Cell (s.width N)) (x : Point 2) : 0 ≤ localWeight s N i x :=
  (s.window N).nonneg ..

theorem local_sum (x : Point 2) : ∑ i, localWeight s N i x = 1 :=
  ((Atlas.number _).symm.sum_comp (fun i => (s.window N).χ i x)).trans ((s.window N).total x)

theorem local_upper (i : Cell (s.width N)) (x : Point 2) : localWeight s N i x ≤ 1 :=
  (single_le_sum (f := fun j => localWeight s N j x)
    (fun _ _ => local_nonneg s N _ _) (mem_univ i)).trans_eq (local_sum s N x)

theorem local_near {i : Cell (s.width N)} {x : Point 2} (h : localWeight s N i x ≠ 0) :
    dist (Atlas.embed x) i.center < s.fine N := by
  have h₀ := (s.window N).near ((Atlas.number _).symm i) x h
  change dist (Atlas.embed x) (Atlas.number _ ((Atlas.number _).symm i)).center < _ at h₀
  rwa [Equiv.apply_symm_apply] at h₀

theorem local_continuous (i : Cell (s.width N)) : Continuous (localWeight s N i) :=
  ((s.window N).growth _).1.continuous

def Separated (A : ℝ) (e : Fin n → Cell m) :=
  Pairwise fun i j => A/m < dist (e i).center (e j).center

theorem Separated.injective {e : Fin n → Cell m} (h : Separated A e) (ha : 0 ≤ A) :
    Function.Injective e := by
  intro i j he
  by_contra hn
  have hd : A/m < dist (e i).center (e j).center := h hn
  rw [he,dist_self] at hd
  exact (div_nonneg ha (Nat.cast_nonneg _)).not_gt hd

def mask (A : ℝ) (x : Config 2 n) :=
  ∑ e : Fin n → Cell (s.width N), if Separated A e then ∏ i, localWeight s N (e i) (x i) else 0

theorem all (x : Config 2 n) :
    ∑ e : Fin n → Cell (s.width N), ∏ i, localWeight s N (e i) (x i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Cell (s.width N))
    (fun i j => localWeight s N j (x i))]
  simp only [local_sum,prod_const_one]

theorem bounds (A : ℝ) (x : Config 2 n) :
    0 ≤ mask s N A x ∧ mask s N A x ≤ 1 := by
  have hp (e : Fin n → Cell (s.width N)) : 0 ≤ ∏ i : Fin n, localWeight s N (e i) (x i) :=
    prod_nonneg fun _ _ => local_nonneg s N _ _
  refine ⟨sum_nonneg fun e _ => ?_,le_trans ?_ (all s N x).le⟩
  · split
    · exact hp _
    exact le_rfl
  refine sum_le_sum fun e _ => ?_
  split
  · exact le_rfl
  exact hp _

theorem continuous_mask (A : ℝ) : Continuous (mask (n := n) s N A) := by
  refine continuous_finsetSum _ fun e _ => ?_
  by_cases h : Separated A e
  · simp only [ite_eq_left h]
    exact continuous_finsetProd _ fun i _ =>
      (local_continuous s N _).comp (continuous_apply i)
  simp only [ite_eq_right h]
  exact continuous_const

def cutoff (A : ℝ) := (A+8)/(s.width N:ℝ)

theorem full {x : Config 2 n}
    (h : Pairwise fun i j => cutoff s N A < chord (x i) (x j)) :
    mask s N A x = 1 := by
  refine Eq.trans ?_ (all s N x)
  refine sum_congr rfl fun e _ => ?_
  split
  · rfl
  next h' =>
    by_contra hne
    have hv i : localWeight s N (e i) (x i) ≠ 0 :=
      fun hi => hne (prod_eq_zero (mem_univ i) hi).symm
    apply h'
    intro i j hij
    have h₁ := local_near s N (hv i)
    have h₂ := local_near s N (hv j)
    rw [dist_comm] at h₂
    have h₃ := h hij
    rw [cutoff,chord,add_div,show 8/(s.width N:ℝ) = s.fine N + s.fine N by
      unfold Atlas.Resolution.fine; ring] at h₃
    linarith only [h₁,h₂,h₃,dist_triangle (Atlas.embed (x i)) (e i).center (Atlas.embed (x j)),
      dist_triangle (e i).center (e j).center (Atlas.embed (x j))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
