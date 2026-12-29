module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Annular support in the rounded lattice box. The scalar error in
a common replacement is precisely the local error in a product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Critical.Interaction
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}

variable {a ε : ℝ} {F : Bond.Test} {n : ℕ}

/-- The original single oriented bond before subtracting a test. -/
def source (ν : Bond.State) (n : ℕ) (d : Fin 3) : Observable :=
  fun σ => (Unit.p ν n)⁻¹ * (readings ν (bondValue 2 (0,d)) - bondValue 2 (0,d) σ)

theorem sample_support (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (hF : Bond.Annular a F) (hn : 0 < n) :
    DependsOn (Bond.sample ν hS p (reciprocal n hn) F) (box (⌊a * (n:ℝ)⌋₊ / 2) : Set Site) := by
  intro σ τ he
  apply hF
  intro g hg
  have hs := ((lattice_scaled hS (probeUnit ν S p)) (reciprocal n hn)).2
  refine ((hs σ g).congr_fun ?_).unique (hs τ g)
  intro x
  by_cases hx : radius (fun i => (reciprocal n hn).val * (x i:ℝ)) ∈ Set.Ioo (a/4) (a/2)
  · rw [Bond.radius_sample] at hx
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hx.2
    have ht : ‖x‖ ≤ ⌊a/2 * (n:ℝ)⌋₊ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      rw [Int.norm_eq_abs]
      have hxi : |(x i:ℝ)| < a / 2 * n :=
        (NonGaussian.Height.Wave.abs_coord_le (NonGaussian.Height.point x) i).trans_lt h
      rw [← Int.cast_abs] at hxi
      have ht' : |x i| < (⌊a/2 * (n:ℝ)⌋₊:ℤ) + 1 := by
        exact_mod_cast hxi.trans (Nat.lt_floor_add_one _)
      exact_mod_cast Int.le_of_lt_add_one ht'
    have hbox := mem_box_norm.mpr ht
    have hle : ⌊a/2 * (n:ℝ)⌋₊ ≤ ⌊a * (n:ℝ)⌋₊ / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      apply Nat.le_floor
      push_cast
      linarith only [Nat.floor_le ((norm_nonneg _).trans h.le)]
    rw [he x (Critical.Cut.box_subset hle hbox)]
  rw [hg _ hx,inner_zero_left,inner_zero_left]

theorem sample_local (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (hF : Bond.Annular a F) (hn : 0 < n) :
    Local ⌊a * (n:ℝ)⌋₊ (Bond.sample ν hS p (reciprocal n hn) F) :=
  ⟨.of_continuous (Bond.sample ..).continuous,
    (sample_support ν hS p hF hn).mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset ((Nat.div_le_self ..).trans (le_max_right ..))))⟩

theorem Prepared.approx (h : Prepared ν hS p u hu v hv)
    (_hu' : Tendsto u atTop atTop) (_hv' : Tendsto v atTop atTop)
    (ha : 0 < a) (hε : 0 < ε) (d : Fin 3) :
    ∃ F : Bond.Test, Bond.Annular a F ∧
      Approx ν hS p u hu a (fun i => source ν (u i) d) ε F ∧
      Approx ν hS p v hv a (fun i => source ν (v i) d) ε F := by
  obtain ⟨F,hF,h₁,h₂⟩ := h a ha ε hε d
  exact ⟨F,hF,h₁.mono fun i hi => ⟨sample_local ν hS p hF (hu i),hi⟩,
    h₂.mono fun i hi => ⟨sample_local ν hS p hF (hv i),hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
