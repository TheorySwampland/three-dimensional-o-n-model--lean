module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Smear.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a remote mirror, a nonnegative average of small displacements
controls the original reading up to a linear error in the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Smear

open Filter Set Critical NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {ν : Grid.Law} {ρ c s : ℝ} {f : Point 2 → ℝ}

open Displacement (InBox rate rate_pos)
open Shell (mirror mirror_smul mirror_nonneg)

variable {X : Observable} {n : ℕ} {A : ℝ}

theorem expansion (s : ℝ) (f : Point 2 → ℝ) (X : Observable) :
    smear s f X = ∑ z ∈ box ⌊s⌋₊, weight s f z • shift z X := by
  simp only [smear,weight,Finset.smul_sum,smul_smul]

theorem bounded (hX : IsBoundedObservable X) (s : ℝ) (f : Point 2 → ℝ) :
    IsBoundedObservable (smear s f X) := by
  rw [expansion]
  exact .finsetSum _ (fun z => (hX.translate z).smul _) _

theorem inside (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν ⌊s⌋₊ X) (f : Point 2 → ℝ) :
    InBox ν (⌊s⌋₊+⌊s⌋₊) (smear s f X) := by
  rw [expansion]
  exact InBox.sum fun _ hz => (hX.move hν hz).smul _

private theorem one_step (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν ⌊s⌋₊ X)
    (hs : 1 ≤ s) (hn : 8*⌊s⌋₊ ≤ n) (hρ : 0 < ρ) (h₁ : ρ < 1) (hf : Window s ρ c f)
    (hA : mirror ν X (n/2) ≤ A) (z : Site) :
    mirror ν (weight s f z • (shift z X - X)) n ≤ weight s f z * (3*rate*ρ*A) := by
  rw [mirror_smul,abs_of_nonneg (hf.nonneg z)]
  by_cases hz : weight s f z = 0
  · rw [hz,zero_mul,zero_mul]
  have hs' := zero_lt_one.trans_le hs
  have hr : ⌊ρ*s⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono (mul_le_of_le_one_left hs'.le h₁.le)
  have hp : 0 < ⌊s⌋₊ := Nat.floor_pos.mpr hs
  have hq : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn : s ≤ (n:ℝ) := by
    have hu : (⌊s⌋₊:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show ⌊s⌋₊+1 ≤ n by omega)
    exact (Nat.lt_floor_add_one s).le.trans hu
  have he : 3*rate*(⌊ρ*s⌋₊:ℝ)/n ≤ 3*rate*ρ := by
    rw [div_le_iff₀ hq,mul_assoc (3*rate) ρ]
    exact mul_le_mul_of_nonneg_left
      ((Nat.floor_le (mul_pos hρ hs').le).trans (mul_le_mul_of_nonneg_left hsn hρ.le))
      (mul_nonneg (by norm_num) rate_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg z)
  exact (Displacement.change_le hν hX hn (by omega) (by omega) (hf.small z hz)).trans
    (mul_le_mul he hA (mirror_nonneg ..)
      (mul_nonneg (mul_nonneg (by norm_num) rate_pos.le) hρ.le))

theorem Window.control (hf : Window s ρ c f) (hν : IsFreeBoundaryState betaChi ν)
    (hX : InBox ν ⌊s⌋₊ X) (hs : 1 ≤ s) (hn : 8*⌊s⌋₊ ≤ n)
    (hρ : 0 < ρ) (h₁ : ρ < 1) (hc : 0 < c) (hA : mirror ν X (n/2) ≤ A) :
    mirror ν X n ≤ mirror ν (smear s f X) n / c + 3*rate*ρ*A := by
  let w := ∑ z ∈ box ⌊s⌋₊, weight s f z
  have hw : 0 < w := hc.trans_le hf.mass
  let Y z := weight s f z • (shift z X - X)
  have hy (z) (hz : z ∈ box ⌊s⌋₊) : InBox ν n (Y z) :=
    (((hX.move hν hz).enlarge (by omega : ⌊s⌋₊+⌊s⌋₊ ≤ n)).sub
      (hX.enlarge (by omega))).smul _
  have he : w • X = smear s f X - ∑ z ∈ box ⌊s⌋₊, Y z := by
    simp only [Y,w,expansion,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul,sub_sub_cancel]
  have hu : mirror ν (∑ z ∈ box ⌊s⌋₊, Y z) n ≤ w * (3*rate*ρ*A) := by
    unfold w
    rw [Finset.sum_mul]
    exact (Displacement.sum_le hν hy).trans (Finset.sum_le_sum fun z _ =>
      one_step hν hX hs hn hρ h₁ hf hA z)
  have hv : w * mirror ν X n ≤ mirror ν (smear s f X) n + w * (3*rate*ρ*A) := by
    rw [← abs_of_pos hw,← mirror_smul,he,abs_of_pos hw]
    exact (Displacement.sub_le hν ((inside hν hX f).enlarge (by omega))
      (InBox.sum hy)).trans (add_le_add le_rfl hu)
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_left (mirror_nonneg ..) hc hf.mass) le_rfl)
  rw [← sub_le_iff_le_add,le_div_iff₀ hw,mul_comm, mul_sub]
  exact sub_le_iff_le_add.mpr hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Smear
end
