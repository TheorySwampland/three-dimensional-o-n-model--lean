module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Place
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Assign

/-! The endpoints of an ordinary cluster are close at the renewal scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset Cumulant


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b s X : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {x : Endpoint f n → Site} {U : Finset ↥D} {i j : Endpoint f n}

theorem gap_le (a b c d : ℝ) : |a-b| ≤ |a-c| + |c-d| + |b-d| := by
  rw [abs_sub_comm b d]
  exact (abs_sub_le _ d _).trans (add_le_add_left (abs_sub_le _ c _) _)

theorem scaled (W : ℕ) {a b z : ℝ} (h : |a - b| ≤ z) :
    |(W:ℝ)*a - W*b| ≤ W*z := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg W)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem Placed.near (hx : Placed A W D ξ x X) (hv : Room K b X)
    (hU : U ∈ sets A X D ξ) (hi : i.1 ∈ labels U) (hj : j.1 ∈ labels U) :
    Near (W * step X) (x i) (x j) := by
  have hi' := sub_labels U hi
  have hj' := sub_labels U hj
  have h₁ := (mem_labels _ hi').mp hi
  have h₂ := (mem_labels _ hj').mp hj
  obtain ⟨hc,hd⟩ := mem_kept.mp hU
  have hm := mul_le_mul_of_nonneg_left hv.short (Nat.cast_nonneg W)
  have ht (c : Fin 3) (h : c ≠ 0) (hh : |(ξ i.1 c : ℝ) - ξ j.1 c| ≤ close X) :
      |(x i c:ℝ) - x j c| ≤ W * step X := by
    refine (gap_le _ _ (W * (ξ i.1 c : ℝ)) (W * (ξ j.1 c : ℝ))).trans ?_
    linarith only [hx.tangent i hi' _ h,hx.tangent j hj' _ h,scaled W hh,hm]
  intro c
  rw [Int.cast_sub]
  obtain ⟨hd₁,hd₂⟩ := hc.diam _ h₁ _ h₂
  fin_cases c
  · have ht₁ := hx.normal i hi' (fun he => disjoint_left.mp hd h₁ (Price.mem_coarse.mpr he))
    have ht₂ := hx.normal j hj' (fun he => disjoint_left.mp hd h₂ (Price.mem_coarse.mpr he))
    refine (abs_sub_le _ (A.p:ℝ) _).trans ?_
    rw [abs_sub_comm (A.p:ℝ)]
    change |(x i 0:ℝ) - A.p| + |(x j 0:ℝ) - A.p| ≤ _
    linarith only [ht₁,ht₂,abs_nonneg ((x i 0:ℝ) - A.p),hm]
  · rw [gap,coord₁,coord₁] at hd₁
    exact ht 1 (by decide) hd₁
  · rw [gap,coord₂,coord₂] at hd₂
    exact ht 2 (by decide) hd₂

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
