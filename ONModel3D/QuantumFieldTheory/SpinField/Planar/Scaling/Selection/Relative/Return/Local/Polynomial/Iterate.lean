module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Kill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Block

/-! The order of vanishing of a controlled reading's lattice differences
can be chosen uniformly over all displacements and all regular tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference Meet.Reading Stress
open Equator.Rigid (normalizedKernel)
open Letter.Packet Letter.Packet.Field
open Stress.Insertion.Radial (Band band_mono)
open LocalTest (regular eliminate)
open Meet.Restart.Layer (shiftMap)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

theorem power_zero_all (v : Model Q Δ m A) (L : Module.Dual ℝ (regular v.fixed))
    (hL : Controlled L) (h : ∀ i x, L (eliminate v.estimates i x) = L x) :
    ∃ N : ℕ, ∀ (u : Site) (n : ℕ), N ≤ n →
      ∀ x, L (((shiftMap v.fixed v.homogeneous u - 1)^n) x) = 0 := by
  obtain ⟨B,hB⟩ := Local.kill_table v L hL h
  obtain ⟨k,hk⟩ := exists_nat_ge B
  refine ⟨k+1,fun u n hn x => ?_⟩
  let D := shiftMap v.fixed v.homogeneous u - 1
  have hctl (j : ℕ) : Controlled (L.comp (D^j)) := by
    induction j with
    | zero => simpa only [pow_zero,Module.End.one_eq_id,LinearMap.comp_id] using hL
    | succ j ih =>
      rw [pow_succ]
      exact controlled (v := v) ih u
  have hzero (y : regular v.fixed) : L ((D^(k+1)) y) = 0 := by
    have he (j : ℕ) : (L.comp (D^(k+1))) (piece y j) = 0 := by
      obtain ⟨f,hf⟩ := v.representative (piece y j) (piece_local y j)
      obtain ⟨N,g,hg,hhigh⟩ := tower hf u k
      exact hB N g _ hg ((Submodule.orthogonal_le (band_mono hk)) hhigh)
    have hz := (piece_absolute y).killed (hctl (k+1)) he
    rw [piece_sum] at hz
    exact hz
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  change L ((D^(k+1+d)) x) = 0
  rw [pow_add]
  exact hzero ((D^d) x)

theorem power_zero (v : Model Q Δ m A) (u : Site) (L : Module.Dual ℝ (regular v.fixed))
    (hL : Controlled L) (h : ∀ i x, L (eliminate v.estimates i x) = L x) :
    ∃ n : ℕ, ∀ x, L (((shiftMap v.fixed v.homogeneous u - 1)^n) x) = 0 := by
  obtain ⟨N,hN⟩ := power_zero_all v L hL h
  exact ⟨N,hN u N le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
