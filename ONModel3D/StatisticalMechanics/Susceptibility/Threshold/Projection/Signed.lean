module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Grid
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Record

/-! Insert the orthogonal remainder into the moving compactness theorem.
All radii are measured from the original base until the starting level
is moved to zero. The terminal projection still has norm one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField Synchronous
open Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Heated.Rigid.Truncate (high)

variable {ν : State} {p : Ultrafilter ℕ} {N i k : ℕ → ℕ} {U X : ℕ → Reading}
    {V W : ℕ → Space ν} {s : Line.Rate} {M ρ : ℝ}

private theorem norm_one {j : ℕ} (hw : W j = vec ν (X j))
    (hn : ‖(Line.grid ν N U (i j)).P (k j) (W j)‖ = 1) :
    dyadic ν (N ∘ i) X j (k j) = 1 := by
  rw [hw] at hn
  exact hn

theorem controlled_record {j : ℕ}
    (hn : ‖(Line.grid ν N U (i j)).P (k j) (W j)‖ = 1)
    (hc : (Line.grid ν N U (i j)).Controlled s (V j) (W j) (k j))
    (hw : W j = vec ν (X j)) :
    Orbit.History (dyadic ν (N ∘ i) X j) s.t (k j) (s.B*s.q) 1 s.growth := by
  have hd := norm_one (X := X) (i := i) (k := k) (j := j) hw hn
  constructor
  · rw [hd,mul_one]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le s.base.le s.extra.le)
  intro l hl hl'
  rw [hd,mul_one]
  have hh := hc.bound l hl hl'
  rw [hw] at hh
  exact hh

theorem controlled_input (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 95/32) (he : (2:ℝ)^ρ = s.B*s.q) (hM : 0 < M)
    (hs : Tendsto (N ∘ i) (p : Filter ℕ) atTop) (hk : Tendsto k (p : Filter ℕ) atTop)
    (ht : ∀ j, s.t ≤ k j)
    (hn : ∀ j, ‖(Line.grid ν N U (i j)).P (k j) (W j)‖ = 1)
    (hc : ∀ j, (Line.grid ν N U (i j)).Controlled s (V j) (W j) (k j))
    (hw : ∀ᶠ j in p, W j = vec ν (X j))
    (hx : ∀ᶠ j in p, DependsOn (X j) (box (2^s.t*N (i j)) : Set Site))
    (hi : ∀ᶠ j in p, high betaChi 128 (X j) (2^s.t*N (i j)) ≤ M * (s.B*s.q)^(k j)) :
    Compact.Input ν p (mesh (N ∘ i) k) (fun j => 2^s.t*N (i j)) X ρ ((2:ℝ)^ρ*s.growth) := by
  let t := fun _ : ℕ => s.t
  have ht' : Tendsto (fun j => k j - t j) (p : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hk.eventually_ge_atTop (a+s.t)] with j hj
    dsimp [t]
    omega
  have hp := pow_pos (mul_pos s.B_pos s.q_pos) s.t
  apply record_input hν hρ hρ' one_pos s.growth_pos (mul_pos hM hp) (rebase_late hs t) ht'
    (.of_forall fun j => (rebase_mesh (N ∘ i) (show t j ≤ k j from ht j)).symm) _ hx
  · filter_upwards [hw,hi] with j h h'
    have hd := norm_one (X := X) (i := i) (k := k) (j := j) h (hn j)
    refine h'.trans_eq ?_
    change M * (s.B*s.q)^(k j) = M * (s.B*s.q)^s.t *
      (((2:ℝ)^ρ)^(k j - t j) * dyadic ν (rebase (N ∘ i) t) X j (k j - t j))
    rw [rebase_dyadic,Nat.add_sub_of_le (show t j ≤ k j from ht j),hd,mul_one,
      he,mul_assoc,← pow_add,Nat.add_sub_of_le (ht j)]
  filter_upwards [hw] with j h
  rw [he]
  exact rebase_record (show t j ≤ k j from ht j) (controlled_record
    (X := X) (i := i) (k := k) (j := j) (hn j) (hc j) h)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
