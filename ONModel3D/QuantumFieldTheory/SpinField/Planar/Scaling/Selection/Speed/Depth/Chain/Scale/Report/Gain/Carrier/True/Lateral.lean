module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Family
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The turns and the short moves of a large cell are sums over the first
layer of small cells of the same functions of one small cell. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Layer.Band (Tree.combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem front_cells (n : ℕ) (j : Fin 3) :
    front n j = cells (fun _ => -(n:ℤ)) (update (fun _ => (n:ℤ)) j (-n)) := by
  ext u
  rw [front,mem_filter,box_mem_iff,mem_cells]
  constructor
  · rintro ⟨h,hj⟩ k
    by_cases hk : k = j
    · rw [hk,update_self,hj]
      exact ⟨le_rfl,le_rfl⟩
    · rw [update_of_ne hk]
      exact h k
  · intro h
    have hj := h j
    rw [update_self] at hj
    refine ⟨fun k => ?_,by omega⟩
    by_cases hk : k = j
    · rw [hk]
      omega
    · have := h k
      rwa [update_of_ne hk] at this

theorem lane_shift (e : Fin 3 → Bool) (t : Site) (S : ℕ) (j : Fin 3) (x : Site) (c : ℤ) (v : Site) (σ : Ω) :
    lane e t S j x c (StatisticalMechanics.shift v σ) = lane e (v+t) S j (v+x) c σ := by
  unfold lane
  rw [wedge_shift]
  refine congrArg (wedge e (v+x) · (v+t) σ) (funext fun k => ?_)
  by_cases hk : k = j
  · subst k
    simp only [Pi.add_apply,update_self]
    ring
  · simp only [Pi.add_apply,update_of_ne hk]
    ring

/-- The far ends seen from the small cell u. -/
@[expose] def seenFrom (t : Site) (s : ℕ) (u : Site) : Site := fun k => t k - s*u k

theorem lane_front (e : Fin 3 → Bool) (t x : Site) (n s : ℕ) (j : Fin 3) (c : ℤ) (σ : Ω) :
    lane e t ((2*n+1)*s) j (fun k => x k - n*s) c σ = ∑ u ∈ front n j,
      lane e (seenFrom t s u) s j x c (StatisticalMechanics.shift (node s 0 u) σ) := by
  let φ : Fin 3 → ℤ → ℤ := fun k y => if k = j then (if y = -(n:ℤ) then x k - n*s else x k - n*s + c)
    else x k + s*y
  have h := wedge_cells e φ t (a := fun _ => -(n:ℤ)) (b := update (fun _ => (n:ℤ)) j (-n)) (fun k => by
    by_cases hk : k = j
    · rw [hk,update_self]
      omega
    · rw [update_of_ne hk]
      omega) σ
  have h₁ : (fun k => φ k (-(n:ℤ))) = fun k => x k - n*s := by
    funext k
    simp only [φ]
    split_ifs <;> ring
  have h₂ : (fun k => φ k (update (fun _ => (n:ℤ)) j (-n) k + 1)) =
      update (fun k => x k - n*s + ((2*n+1)*s : ℕ)) j (x j - n*s + c) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [φ]
    · simp only [φ,hk,ite_false,update_of_ne hk]
      push_cast
      ring
  rw [h₁,h₂,← front_cells] at h
  refine h.symm.trans (sum_congr rfl fun u hu => ?_)
  have huj : u j = -(n:ℤ) := (mem_filter.mp hu).2
  rw [lane_shift]
  have ht : node s 0 u + seenFrom t s u = t := funext fun k => by simp [node,seenFrom]
  rw [ht]
  unfold lane
  refine congrFun (congrArg₂ (fun l r => wedge e l r t) (funext fun k => ?_) (funext fun k => ?_)) σ
  · by_cases hk : k = j
    · subst k
      simp only [φ,huj,ite_true,Pi.add_apply,node,Pi.zero_apply]
      ring
    · simp only [φ,hk,ite_false,Pi.add_apply,node,Pi.zero_apply]
      ring
  · by_cases hk : k = j
    · subst k
      have : ¬(-(n:ℤ)+1 = -n) := by omega
      simp only [φ,huj,this,ite_true,ite_false,Pi.add_apply,node,Pi.zero_apply,update_self]
      ring
    · simp only [φ,hk,ite_false,Pi.add_apply,node,Pi.zero_apply,update_of_ne hk]
      ring

theorem plate_side (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q x : ℤ) {l l' r r' : Site}
    (hl : ∀ k, k ≠ j → l k = l' k) (hr : ∀ k, k ≠ j → r k = r' k) :
    plate e t j p q l r x = plate e t j p q l' r' x := by
  have hu {y y' : Site} (h : ∀ k, k ≠ j → y k = y' k) (p : ℤ) : update y j p = update y' j p := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · rw [update_of_ne hk,update_of_ne hk,h k hk]
  funext σ
  simp only [plate,band_wedge,hu hl,hu hr]

theorem plate_front (e : Fin 3 → Bool) (t x : Site) (n s : ℕ) (j : Fin 3) (p q y : ℤ) (σ : Ω) :
    plate e t j p q (fun k => x k - n*s) (fun k => x k - n*s + ((2*n+1)*s : ℕ)) y σ = ∑ u ∈ front n j,
      plate e (seenFrom t s u) j (p+n*s) (q+n*s) x (fun k => x k + s) (y+n*s)
        (StatisticalMechanics.shift (node s 0 u) σ) := by
  have h := plate_cells e t j p q y (fun k v => x k + s*v) (a := fun _ => -(n:ℤ))
    (b := update (fun _ => (n:ℤ)) j (-n)) (fun k => by
      by_cases hk : k = j
      · rw [hk,update_self]
      · rw [update_of_ne hk]
        omega) (by rw [update_self]) σ
  rw [← front_cells] at h
  have h₁ : plate e t j p q (fun k => x k - n*s) (fun k => x k - n*s + ((2*n+1)*s : ℕ)) y =
      plate e t j p q (fun k => x k + s*-(n:ℤ)) (fun k => x k + s*(update (fun _ => (n:ℤ)) j (-n) k+1)) y :=
    plate_side e t j p q y (fun k _ => by ring) fun k hk => by
      rw [update_of_ne hk]
      push_cast
      ring
  rw [h₁]
  refine h.symm.trans (sum_congr rfl fun u hu => ?_)
  have huj : u j = -(n:ℤ) := (mem_filter.mp hu).2
  rw [plate_shift]
  have ht : node s 0 u + seenFrom t s u = t := funext fun k => by simp [node,seenFrom]
  have hj : node s 0 u j = -(n*s:ℤ) := by simp only [node,huj,Pi.zero_apply]; ring
  rw [ht,hj]
  have e₁ (z : ℤ) : -(n*s:ℤ)+(z+n*s) = z := by ring
  rw [e₁,e₁,e₁]
  refine congrFun (plate_side e t j p q y (fun k _ => ?_) fun k _ => ?_) σ
  · simp only [Pi.add_apply,node,Pi.zero_apply]
    ring
  · simp only [Pi.add_apply,node,Pi.zero_apply]
    ring

theorem out_seen {n s : ℕ} (e : Fin 3 → Bool) {u : Site} (hu : ∀ k, |u k| ≤ n) :
    Out e 4 (13*n+7) s (seenFrom (rimEnd e (6*((2*n+1)*s : ℕ))) s u) := by
  intro k
  have h₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have h₁ := abs_le.mp (hu k)
  have h₂ : -(n*s:ℤ) ≤ s*u k := by
    have := mul_le_mul_of_nonneg_left h₁.1 h₀
    linarith only [this]
  have h₃ : s*u k ≤ (n*s:ℤ) := by
    have := mul_le_mul_of_nonneg_left h₁.2 h₀
    linarith only [this]
  have h₄ : (0:ℤ) ≤ n*s := by positivity
  simp only [seenFrom,rimEnd]
  push_cast
  split_ifs <;> constructor <;> linarith only [h₀,h₂,h₃,h₄]

theorem front_size {n : ℕ} {j : Fin 3} {u : Site} (hu : u ∈ front n j) (k : Fin 3) : |u k| ≤ n :=
  abs_le.mpr ((box_mem_iff _ _).mp (mem_filter.mp hu).1 k)

theorem first_combine (n m : ℕ) : first (Tree.combine n m) = fun k => first m k - n*((2*m+1 : ℕ):ℤ) := by
  funext k
  simp only [first,Tree.combine,width]
  push_cast
  ring

theorem width_combined (n m : ℕ) : 2*Tree.combine n m+1 = (2*n+1)*(2*m+1) := by
  simp only [Tree.combine,width]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
