module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Cancel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result

/-! Background two-visit cancellation on a translated window. The
anchor and the second remote endpoint need not agree. The ordinary
susceptibility is required only on the inner window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open NonGaussian NonGaussian.Bridge
open Return (Active)
open Collision (State)

variable {ν : State} {x u : Site} {S : Finset Site} {m M A C : ℝ}

private theorem terminal (hν : Active ν) (x y u z : Site) :
    background ν (x-u) (z-u) (y-u) = fourPoint ν x y u z / twoPoint ν (x-u) := by
  rw [background, fourPoint_swap ν x y u z, fourPoint_comm_right ν u z x y,
    center hν u z y x, Threshold.twoPoint_eq]

private theorem column (hν : Active ν)
    (ha : ∀ w ∈ S, twoPoint ν (w-u) ≤ A)
    (hc : ∀ z ∈ S, twoPoint ν (x-z) ≤ C * twoPoint ν (x-u))
    (hs : ∀ w ∈ S, (∑ z ∈ S, twoPoint ν (w-z)) ≤ M)
    (w : Site) (hw : w ∈ S) :
    (∑ z ∈ S, background ν (x-u) (z-u) (w-u)) ≤ M + S.card * (A*C) := by
  have ht (z) (hz : z ∈ S) :
      background ν (x-u) (z-u) (w-u) ≤ twoPoint ν (w-z) + A*C := by
    have hb : background ν (x-u) (z-u) (w-u) ≤
        twoPoint ν (w-z) + twoPoint ν (w-u) * twoPoint ν (x-z) / twoPoint ν (x-u) := by
      obtain ⟨β,hβ,rfl⟩ := hν
      simpa only [sub_sub_sub_cancel_right, Threshold.twoPoint_eq] using background_upper hβ.1 (x-u) (z-u) (w-u)
    refine hb.trans (add_le_add le_rfl ?_)
    rw [mul_div_assoc]
    exact mul_le_mul (ha _ hw) ((div_le_iff₀ (hν.twoPoint_pos _)).mpr (hc _ hz))
      (div_nonneg (hν.twoPoint_nonneg _) (hν.twoPoint_nonneg _))
      ((hν.twoPoint_nonneg _).trans (ha _ hw))
  refine (Finset.sum_le_sum ht).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (hs _ hw) le_rfl

/-- Estimate the sum with a split negative label by the true double
insertion at the other label. The denominator from the background
kernel cancels exactly. -/
theorem visit (hν : Active ν) (y : Site) (hm : 0 < m) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hl : ∀ w ∈ S, m * twoPoint ν (x-u) ≤ fourPoint ν u u w x)
    (ha : ∀ w ∈ S, twoPoint ν (w-u) ≤ A)
    (hc : ∀ z ∈ S, twoPoint ν (x-z) ≤ C * twoPoint ν (x-u))
    (hs : ∀ w ∈ S, (∑ z ∈ S, twoPoint ν (w-z)) ≤ M) :
    m * (∑ w ∈ S, fourPoint ν x y u w) ≤ 4 * (M + S.card * (A*C)) * fourPoint ν x y u u := by
  let f := fun w : Site => w-u
  have hi : Set.InjOn f (↑S) := fun _ _ _ _ he => sub_left_inj.mp he
  have hinit (w : Site) (hw : w ∈ S.image f) : m ≤ background ν (x-u) 0 w := by
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hw
    change m ≤ fourPoint ν 0 0 (w-u) (x-u) / twoPoint ν (x-u)
    rw [le_div_iff₀ (hν.twoPoint_pos _), ← Return.Label.center hν u w x]
    exact hl w hw'
  have hcol (w : Site) (hw : w ∈ S.image f) :
      (∑ z ∈ S.image f, background ν (x-u) z w) ≤ M + S.card * (A*C) := by
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.sum_image hi]
    exact column hν ha hc hs w hw'
  have ht : Window.Weighted (background ν (x-u)) 0 (y-u) := by
    obtain ⟨β,hβ,rfl⟩ := hν
    exact Window.free_weighted hβ.1 _ _ _
  have hn (a b) : 0 ≤ background ν (x-u) a b := by
    obtain ⟨β,hβ,rfl⟩ := hν
    exact background_nonneg hβ.1 _ _ _
  have hu := ht.cancel hn _ hm (by positivity) hinit hcol
  have he := terminal hν x y u u
  rw [sub_self] at he
  rw [Finset.sum_image hi, he] at hu
  simp only [f, terminal hν, ← Finset.sum_div, ← mul_div_assoc] at hu
  exact (div_le_div_iff_of_pos_right (hν.twoPoint_pos _)).mp hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
