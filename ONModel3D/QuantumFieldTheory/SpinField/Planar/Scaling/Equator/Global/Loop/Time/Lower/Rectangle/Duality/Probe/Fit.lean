module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Probe
import Mathlib.Tactic.Ring

/-! The four probes fit the spatial and temporal margins and preserve cancellation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open UniqueCFT.Entropy
open Average.Defect (Layout)
open Light.Slab

theorem probePose_x (g : Layout) (i : Inner.Slot) (z : Sweep.Site) :
    (probePose g i).atSite z 0 =
      if i.1 = 0 then z 0+g.shift 0 else 2*(g.d.val : ℤ)-1-(z 0+g.shift 0) := by
  by_cases hi : i.1 = 0
  · simp [probePose,Plate.Pose.atSite,Angular.changeSite,hi]
  · simp [probePose,Plate.Pose.atSite,Angular.changeSite,hi]
    ring

theorem probePose_y (g : Layout) (i : Inner.Slot) (z : Sweep.Site) :
    (probePose g i).atSite z 1 = z 1+g.shift 1-((g.b₀.val/2 : ℕ) : ℤ) := by
  simp [probePose,Plate.Pose.atSite,Angular.changeSite,add_sub_assoc]

theorem probes_region {n : ℕ} (g : Layout) (P : Plate.Probe n) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (i : Inner.Slot) : ((probes g P p).probe i).region = P.region := by
  change (if i.1 = i.2 then P else P.conjugate).region = P.region
  split <;> rfl

private theorem neighbourhood_mono {A B : Finset Sweep.Site} (h : A ⊆ B) :
    Angular.edgeNeighbourhood A ⊆ Angular.edgeNeighbourhood B := by
  unfold Angular.edgeNeighbourhood
  apply Finset.biUnion_mono
  intro j _
  have hs : Angular.edgeStarts A j ⊆ Angular.edgeStarts B j := by
    intro z hz
    exact Angular.mem_edgeStarts.mpr ((Angular.mem_edgeStarts.mp hz).imp
      (fun ha => h ha) (fun ha => h ha))
  exact Finset.union_subset_union hs (Finset.image_subset_image hs)

private theorem slot_coordinate (x : ZMod 2) :
    (x = 0 ∧ x.val = 0) ∨ (x ≠ 0 ∧ x.val = 1) :=
  (by decide : ∀ x : ZMod 2, (x = 0 ∧ x.val = 0) ∨ (x ≠ 0 ∧ x.val = 1)) x

/-- The available guard absorbs the time offset and the reflected width offset. -/
theorem probes_fit {g : Layout} {J s₀ C M m n : ℕ} {K : ℕ → ℝ} {r : ℝ}
    {B E : Finset Sweep.Site} (h : g.Fits J K s₀ C M r m B E) (hJ : 0 < J)
    (P : Plate.Probe n) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (hB : P.sites ⊆ B) :
    (probes g P p).Fits g.T g.d g.h g.D g.F g.R' (2*(g.L : ℤ)) := by
  have hreg (i : Inner.Slot) : ((probes g P p).probe i).region ⊆ Angular.edgeNeighbourhood B := by
    rw [probes_region]
    exact neighbourhood_mono hB
  have hR : 1 ≤ g.R' :=
    (Nat.succ_le_of_lt (Nat.mul_pos hJ h.order_pos)).trans h.guard
  have hT : g.T.val/2 = 4*g.L := by have hp := h.period; omega
  have hT' : ((4*g.L : ℕ) : ℤ) = 4*(g.L : ℤ) := by simp only [Nat.cast_mul,Nat.cast_ofNat]
  have hcap : 2*(g.b₀.val/2) = g.b₀.val := by
    obtain ⟨q,hq⟩ := h.short_alignment
    omega
  have hcap' : (2 : ℤ)*((g.b₀.val/2 : ℕ) : ℤ) = (g.b₀.val : ℤ) := by exact_mod_cast hcap
  have hu : (g.u.val : ℤ) = (g.h : ℤ)+1+(g.b₀.val : ℤ) := by exact_mod_cast h.height_split
  constructor
  · intro i
    change |(if i.2 = 0 then 2*(g.L : ℤ) else 6*(g.L : ℤ)-1) -
      (2*(g.L : ℤ) + ((g.T.val/2 : ℕ) : ℤ)*(i.2.val : ℤ))| ≤ (g.R' : ℤ)
    rw [hT,hT']
    rcases slot_coordinate i.2 with ⟨hi,hv⟩ | ⟨hi,hv⟩
    · rw [ite_eq_left hi,hv,Nat.cast_zero,mul_zero,add_zero,sub_self,abs_zero]
      exact Int.natCast_nonneg _
    · rw [ite_eq_right hi,hv,Nat.cast_one,mul_one]
      rw [show 6*(g.L : ℤ)-1-(2*(g.L : ℤ)+4*(g.L : ℤ)) = -1 by omega,abs_neg,abs_one]
      exact_mod_cast hR
  · intro i z hz
    have hx := (h.interior z (hreg i hz)).1
    change |2*((probePose g i).atSite z 0 - (g.d.val : ℤ)*(i.1.val : ℤ)) -
      (g.d.val : ℤ)| + 32*(g.R' : ℤ) ≤ (g.D : ℤ)
    rw [probePose_x]
    rcases slot_coordinate i.1 with ⟨hi,hv⟩ | ⟨hi,hv⟩
    · rw [ite_eq_left hi,hv,Nat.cast_zero,mul_zero,sub_zero]
      omega
    · rw [ite_eq_right hi,hv,Nat.cast_one,mul_one]
      have hcore : |2*(z 0+g.shift 0)-(g.d.val : ℤ)| ≤ (g.D : ℤ)-32*(g.R' : ℤ)-2 := by omega
      obtain ⟨hlo,hhi⟩ := abs_le.mp hcore
      have href : |2*((2*(g.d.val : ℤ)-1-(z 0+g.shift 0))-(g.d.val : ℤ))-
          (g.d.val : ℤ)| ≤ (g.D : ℤ)-32*(g.R' : ℤ) := by
        rw [abs_le]
        omega
      omega
  · intro i z hz
    have hy := (h.interior z (hreg i hz)).2
    change |2*(probePose g i).atSite z 1-((g.h : ℤ)+1)| + 32*(g.R' : ℤ) ≤ (g.F : ℤ)
    rw [probePose_y]
    rw [show 2*(z 1+g.shift 1-((g.b₀.val/2 : ℕ) : ℤ))-((g.h : ℤ)+1) =
      2*(z 1+g.shift 1)-(g.u.val : ℤ) by omega]
    omega

theorem probes_cancellation {n m H : ℕ} (g : Layout) (P : Plate.Probe n)
    {p : (ℤ → ℂ) →ₗ[ℂ] ℂ} (hp : Cancellation m H p) (i : Inner.Slot) :
    Cancellation m H ((probes g P p).weight i) := by
  change Cancellation m H (if i.1 = i.2 then p else dual p)
  split
  · exact hp
  · exact hp.dual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
