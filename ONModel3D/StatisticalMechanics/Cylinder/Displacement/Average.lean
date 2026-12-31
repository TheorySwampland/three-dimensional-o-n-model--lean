module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Kernel

/-! Translate a remote displacement through a disk of source sites. All
translated endpoints lie in one separated set, so the bound for a
single endpoint gains the volume of the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {h β : ℝ} {k : Fin N}
open Direction (north)
open Stiffness.Slab (torusKernel)
variable {l v : ℝ}

theorem disk_lower (i : Torus L b d) (hv : 0 ≤ v)
    (hl : 2*v ≤ L.val) (hb : 2*v ≤ b.val) (hd : 2*v ≤ d.val) :
    v^3 ≤ ((disk v i).card : ℝ) := by
  rw [card_disk,Nat.cast_mul,Nat.cast_mul,pow_succ,pow_two,mul_assoc]
  exact mul_le_mul (le_interval L hv hl)
    (mul_le_mul (le_interval b hv hb) (le_interval d hv hd) hv (by positivity))
    (by positivity) (by positivity)

def outside (i : Torus L b d) (v : ℝ) := Finset.univ.filter fun y => 2*v ≤ gap i y

theorem apart_outside (i : Torus L b d) (v : ℝ) : apart v (disk v i) (outside i v) := by
  intro x hx y hy
  change v ≤ gap x y
  linarith only [(Finset.mem_filter.mp hy).2,mem_disk.mp hx,gap_triangle i x y]

theorem shift_sum (hk : k ≠ 0) (hβ : 0 ≤ β) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hx : j ∈ disk v i) (hb : ∀ y ∈ B, 4*v ≤ gap i y) :
    (∑ y ∈ B, weight k β h (y-i)) ≤ ∑ y ∈ outside i v, weight k β h (y-j) := by
  let f := fun y => y + (j-i)
  have he (y) : f y - j = y-i := by unfold f; abel
  have hm : ∀ y ∈ B, f y ∈ outside i v := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hg : gap j (f y) = gap i y := by rw [gap,gap,he]
    linarith only [hb y hy,hg,mem_disk.mp hx,hv,gap_triangle j i (f y),gap_comm i j]
  refine Finset.sum_le_sum_of_injOn f (fun _ _ _ _ eq => add_right_cancel eq)
    (Finset.image_subset_iff.mpr hm) (fun y _ => ?_)
    (fun _ _ _ => weight_nonneg hk hβ hh _)
  rw [he]

theorem Rotated.average (e : Rotated E k) (hN : 2 ≤ N.val) (hβ : 0 ≤ β)
    (hh : 0 < h) (hv : 0 < v) (ht : v ≤ l/8)
    (hw : 2*v ≤ L.val) (hb : 2*v ≤ b.val) (hd : 2*v ≤ d.val)
    (prev : Envelope (net L b d β) (High.field N L b d h) E h l v X)
    (B : Finset (Torus L b d)) (i : Torus L b d) (hB : ∀ y ∈ B, 4*v ≤ gap i y) :
    mean (spinAction (net L b d β) (High.field N L b d h))
      (endpoint (net L b d β) (High.field N L b d h) E.p (mark h B) i) ≤ X / (h*v^3) := by
  have hc : Confined l (disk v i) :=
    ⟨i,fun _ hx => mem_disk.mpr ((mem_disk.mp hx).trans ht)⟩
  have he := (prev _ _ hc (apart_outside i v)).2
  rw [e.pairing] at he
  have hn : 0 ≤ ∑ y ∈ B, weight k β h (y-i) :=
    Finset.sum_nonneg fun _ _ => weight_nonneg e.transverse hβ hh.le _
  rw [e.demand hN]
  refine (div_le_self hn (Real.one_le_sqrt.mpr (by norm_num))).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm _ (h*v^3),mul_assoc]
  refine le_trans ?_ he
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (disk_lower i hv.le hw hb hd) hn).trans ?_) hh.le
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hj => shift_sum e.transverse hβ hh.le hv.le hj hB

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
