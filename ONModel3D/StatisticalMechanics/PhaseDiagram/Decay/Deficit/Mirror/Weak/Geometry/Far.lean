module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Near

/-! The separating tangential coordinate of the cluster gives a physical face for every endpoint in the cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset Cumulant
open Cumulant.Model (IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal)


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b s X : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {x : Endpoint f n → Site} {U : Finset ↥D} {i j : Endpoint f n}

theorem direction {c : Fin 3} (hc : c = 0 ∨ c = 2) :
    ∃ v : Normal, IsFace v ∧ ∀ y z : Site,
      |coord c y - coord c z| ≤ |((v.ht y - v.ht z : ℤ):ℝ)| := by
  rcases hc with rfl | rfl
  · refine ⟨.axis 1,.inl ⟨1,rfl⟩,fun y z => ?_⟩
    change _ ≤ |((2*y 1 - 2*z 1 : ℤ):ℝ)|
    rw [coord₁,coord₁,← mul_sub,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,abs_mul,abs_two]
    linarith [abs_nonneg ((y 1:ℝ) - z 1)]
  refine ⟨.diag 1 2 (by decide) 1 (.inl rfl),.inr ⟨1,2,_,1,_,rfl⟩,fun y z => ?_⟩
  change _ ≤ |(((y 1 + 1*y 2) - (z 1 + 1*z 2):ℤ):ℝ)|
  simp only [coord_sum,one_mul,Int.cast_sub,Int.cast_add,le_refl]

theorem Placed.project (hx : Placed A W D ξ x X) (hi : i.1 ∈ D) {c : Fin 3}
    (hc : c = 0 ∨ c = 2) :
    |coord c (x i) - W * coord c (ξ i.1)| ≤ 2 * (W * close X) := by
  have h₁ := hx.tangent i hi 1 (by decide)
  rcases hc with rfl | rfl
  · rw [coord₁,coord₁]
    exact h₁.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h₁) one_le_two)
  rw [coord_sum,coord_sum,mul_add,add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ (hx.tangent i hi 2 (by decide)))

theorem Placed.far (hx : Placed A W D ξ x X) (hv : Room K b X) (hU : U ∈ sets A X D ξ) :
    ∃ v : Normal, IsFace v ∧ ∀ i : Endpoint f n, i.1 ∈ labels U →
      ∀ j : Endpoint f n, j.1 ∈ D → j.1 ∉ labels U →
      6 * (W * top X) ≤ |((v.ht (x i) - v.ht (x j) : ℤ):ℝ)| := by
  have h := (mem_kept.mp hU).1
  obtain ⟨a,ha,c,hc,hh⟩ := h.far
  obtain ⟨v,hv',hg⟩ := direction hc
  refine ⟨v,hv',fun i hi j hj hj' => le_trans ?_ (hg _ _)⟩
  have hi' := sub_labels U hi
  have h₁ := (mem_labels _ hi').mp hi
  have h₂ := mt (mem_labels _ hj).mpr hj'
  have h₃ : Weak.far X ≤ 2 * close X + |coord c (ξ i.1) - coord c (ξ j.1)| :=
    (hh ⟨j.1,hj⟩ h₂).trans ((abs_sub_le _ (coord c (ξ i.1)) _).trans
      (add_le_add_left (h.dist ha h₁ c) _))
  have h₄ := mul_le_mul_of_nonneg_left (hv.large.trans h₃) (Nat.cast_nonneg W)
  have hs (p q : ℝ) : W * |p - q| = |(W:ℝ)*p - W*q| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg W : (0:ℝ) ≤ W)]
  rw [mul_add _ (2 * close X),hs] at h₄
  have h₅ := gap_le (W * coord c (ξ i.1)) (W * coord c (ξ j.1))
    (coord c (x i)) (coord c (x j))
  rw [abs_sub_comm _ (coord c (x i)),abs_sub_comm (W * coord c (ξ j.1)) (coord c (x j))] at h₅
  linarith only [h₄,h₅,hx.project hi' hc,hx.project hj hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
