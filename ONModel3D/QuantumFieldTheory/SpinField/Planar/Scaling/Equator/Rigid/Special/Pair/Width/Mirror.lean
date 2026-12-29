module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # Comparing the physical divergences on a mirror

The interior prediction wall is at one sixteenth of the mirror distance.
The fourth power of its radius pays for one discrete derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

private theorem interior (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, let L := ⌊ρ/16*n⌋₊
      0 < L ∧ 8*L < ⌊ρ*n⌋₊ ∧ (n:ℝ) ≤ (32/ρ) * L := by
  have hp : 0 < ρ/16 := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hp).eventually_ge_atTop 1]
    with n hn
  intro L
  have ht : 1 ≤ ρ/16*n := hn
  have hlow : ρ/16*n/2 < (L:ℝ) := Nat.div_two_lt_floor ht
  have hhigh : (L:ℝ) ≤ ρ/16*n := Nat.floor_le (by positivity)
  have hL : 0 < L := Nat.cast_pos.mp (by linarith only [hlow,ht] : (0:ℝ) < L)
  refine ⟨hL,?_,?_⟩
  · have hm : ((8*L + 1 : ℕ):ℝ) ≤ ρ*n := by
      push_cast
      linarith only [ht,hhigh]
    exact Nat.le_floor hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
  linarith only [hlow]

private theorem price {U : Raw} {J : ℝ} (hJ : 0 < J)
    (hb : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8*r < s → Shell.mirror ν X s ≤ J * prediction X r)
    (hρ : 0 < ρ) (hL : 0 < L) (hs : 8*L < ⌊ρ*n⌋₊) (hn : (n:ℝ) ≤ 32/ρ*L)
    (j : Fin 3) (hx : InBox ν L (divergence U j)) :
    (n:ℝ)^4 * Shell.mirror ν (divergence U j) ⌊ρ*n⌋₊ ≤
      J * (32/ρ)^4 * total U L := by
  have he := hb L hL _ hx.measurable hx.memLp hx.dependsOn _ hs
  have hp := prediction_nonneg (divergence U j) L
  have hd : (L:ℝ)^4 * prediction (divergence U j) L ≤ total U L :=
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => prediction (divergence U j) L)
        (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)) (by positivity)).trans
      (bill_le_total U L)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^4)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4)
    (mul_nonneg hJ.le hp)).trans ?_
  rw [mul_pow]
  exact (le_of_eq (by ring : (32/ρ)^4 * (L:ℝ)^4 * (J * prediction (divergence U j) L) =
    J * (32/ρ)^4 * ((L:ℝ)^4 * prediction (divergence U j) L))).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))

theorem mirror (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ j, (n:ℝ)^4 * Shell.mirror ν
        (divergence (reading U (reportScale α κ) A n - atWidth U A n ε) j) ⌊ρ*n⌋₊ ≤ B * ε^δ := by
  have hs : 0 < ρ/16 := by positivity
  obtain ⟨δ,B,hδ,hB,he⟩ := compare hν hk hA hp hU hr hs (by linarith only [hu])
  obtain ⟨J,hJ,hb⟩ := Shell.mirror_bound_of_twist hν Current.bounded_twist
  refine ⟨δ,J * (32/ρ)^4 * B,hδ,by positivity,?_⟩
  filter_upwards [he,support (W := W) (Y := Y) hν hk hA hp hs] with ε h₁ h₂
  filter_upwards [h₁,h₂,interior hρ] with n hn hx hl
  intro U j
  refine (price hJ hb hρ hl.1 hl.2.1 hl.2.2 j (hx j)).trans ?_
  rw [mul_assoc (J * (32/ρ)^4)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width
end
