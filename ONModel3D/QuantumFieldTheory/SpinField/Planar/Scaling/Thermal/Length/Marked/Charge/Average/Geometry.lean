module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Two ordered subcubes of positive relative volume and one common
domain for both changes of variables. The background site stays
in the negative orthant at distance at least the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Average

open NonGaussian ResidencePower Bridge Qualification
open Encounter (cube mem_cube cube_card)
open Collision (State)
open Return (Active)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {D L r R : ℕ} {x y b : Site}

def sources (R : ℕ) : Finset Site := cube (fun _ => 10*(R:ℤ)) R

def sinks (R : ℕ) : Finset Site :=
  (box (20*R)).filter fun u => (R:ℝ) ≤ ‖u‖ ∧ u ≤ 0

def marks (r L : ℕ) : Finset Site :=
  (box (L*r)).filter fun z => 0 ≤ z ∧ (r:ℤ) ≤ z 0

theorem sector (r L : ℕ) : Visit.Sector r L (marks r L) :=
  ⟨Finset.filter_subset .., fun _ hz => (Finset.mem_filter.mp hz).2⟩

theorem windows (D r : ℕ) :
    ∃ E F : Finset Site, E ⊆ near r ∧ F ⊆ far D r ∧ (∀ x ∈ E, ∀ y ∈ F, x ≤ y) ∧
      1/8 * (r:ℝ)^3 ≤ E.card ∧ 1/8 * (r:ℝ)^3 ≤ F.card := by
  let k := (r+1)/2
  let p : Site := Pi.single 0 (2*(r:ℤ))
  let q : Site := Pi.single 0 ((↑(D*(5*r) : ℕ) : ℤ) + 4*r)
  let v : Site := fun i => q i + (↑(r/2:ℕ):ℤ)
  have hv (o : Site) : 1/8 * (r:ℝ)^3 ≤ (cube o k).card := by
    rw [cube_card, Nat.cast_pow]
    have hk : (r:ℝ) ≤ 2 * k := by exact_mod_cast (show r ≤ 2*k by unfold k; omega)
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg r) hk 3
    linarith only [ht]
  refine ⟨cube p k, cube v k, ?_, ?_, ?_, hv p, hv v⟩
  · intro x hx
    refine mem_cube.mpr fun i => ?_
    have hh := mem_cube.mp hx i
    change p i ≤ x i ∧ x i < p i + r
    unfold k at hh
    omega
  · intro y hy
    refine mem_cube.mpr fun i => ?_
    have hh := mem_cube.mp hy i
    change q i ≤ y i ∧ y i < q i + r
    unfold v k at hh
    omega
  intro x hx y hy i
  have hh := mem_cube.mp hx i
  have ht := mem_cube.mp hy i
  unfold v k at ht
  unfold k at hh
  have hp : p i ≤ q i := by
    simp only [p, q, Pi.single_apply]
    split <;> omega
  have hd : (r+1)/2 ≤ r/2+1 := by
    rw [← Nat.add_div_right r (by decide : 0 < 2)]
    exact Nat.div_le_div_right (by omega)
  have h₁ : (↑((r+1)/2:ℕ):ℤ) ≤ (↑(r/2:ℕ):ℤ) + 1 := by exact_mod_cast hd
  have h₂ : x i < p i + (↑(r/2:ℕ):ℤ) + 1 := by
    rw [add_assoc]
    exact hh.2.trans_le (add_le_add le_rfl h₁)
  exact (Int.lt_add_one_iff.mp h₂).trans ((add_le_add hp le_rfl).trans ht.1)

theorem shell_mem (hx : x ∈ shell D r) : x ∈ marks r (2*extent D) := by
  refine Finset.mem_filter.mpr ⟨Critical.Cut.box_subset ?_ (shell_subset D r hx), ?_⟩
  · rw [mul_assoc]
    omega
  rcases Finset.mem_union.mp hx with hx | hx
  · constructor
    · intro i
      change (0:ℤ) ≤ x i
      have ht := mem_cube.mp hx i
      simp only [Pi.single_apply] at ht
      split at ht <;> omega
    have h := mem_cube.mp hx 0
    rw [Pi.single_eq_same] at h
    omega
  constructor
  · intro i
    change (0:ℤ) ≤ x i
    have ht := mem_cube.mp hx i
    simp only [Pi.single_apply] at ht
    split at ht <;> omega
  have h := mem_cube.mp hx 0
  rw [Pi.single_eq_same] at h
  omega

theorem difference_mem (hx : x ∈ near r) (hy : y ∈ far D r) (hxy : x ≤ y) :
    y-x ∈ marks r (2*extent D) := by
  have hx' := shell_subset D r (Finset.mem_union_left _ hx)
  have hy' := shell_subset D r (Finset.mem_union_right _ hy)
  refine Finset.mem_filter.mpr ⟨?_, sub_nonneg.mpr hxy, ?_⟩
  · rw [mul_assoc]
    exact Critical.sub_mem_double_box hy' hx'
  have h₁ := mem_cube.mp hx 0
  have h₂ := mem_cube.mp hy 0
  rw [Pi.single_eq_same] at h₁ h₂
  rw [Pi.sub_apply]
  omega

theorem sink_mem (hR : 2*extent D*r ≤ R) (hx : x ∈ shell D r) (hb : b ∈ sources R) :
    x-b ∈ sinks R := by
  rw [mul_assoc] at hR
  have he (i : Fin 3) : -(20 * (R:ℤ)) ≤ (x-b) i ∧ (x-b) i ≤ -(R:ℤ) := by
    have hx' := (box_mem_iff _ _).mp (shell_subset D r hx) i
    have hb' := mem_cube.mp hb i
    rw [Pi.sub_apply]
    omega
  refine Finset.mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_, ?_, fun i => ?_⟩
  · have := he i
    omega
  · have hu := norm_le_pi_norm (x-b) 0
    rw [Int.norm_eq_abs] at hu
    refine le_trans ?_ hu
    have := he 0
    exact_mod_cast (show (R:ℤ) ≤ |(x-b) 0| from
      le_trans (by omega) (neg_le_abs ((x-b) 0)))
  change (x-b) i ≤ (0:ℤ)
  have := he i
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Average
end
