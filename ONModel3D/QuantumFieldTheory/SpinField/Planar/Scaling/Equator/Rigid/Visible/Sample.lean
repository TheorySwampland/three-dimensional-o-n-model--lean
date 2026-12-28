module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Compare

/-! Pointwise positivity at the chosen cluster suffices for both
normalizations in the lattice comparison. No uniformity in the
cluster law or in the distance to the origin is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter NonGaussian Threshold
open Reflect (Along sites sites_eq index axisIndex realization vanishing mesh)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}

def Samples (ν : State) (Q : FieldLaw 2) : Prop :=
  ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Along (sites ν) (axisIndex ν) u (normalizedKernel Q) (index Q)

theorem Samples.bounded (h : Samples ν Q) (hν : IsFreeBoundaryState betaChi ν) :
    Fuse.Bounded (normalizedKernel Q) := by
  obtain ⟨_, _, ha⟩ := h
  exact Fuse.bounded hν (fun j => ⟨_, _, inv_nonneg.mpr (Real.sqrt_nonneg _), sites_eq ν j⟩) ha

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h₁ : 0 < line Q 1)

include hν hS hp h₁

theorem along (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 Q)) :
    Along (sites ν) (axisIndex ν) u (normalizedKernel Q) (index Q) := by
  constructor
  · have hQ : Q ∈ clusterLaws ν S p := ⟨_, vanishing hu, hl⟩
    have h₂ := positive hν hS hp hQ h₁ 2 two_pos
    let n := fun i => u i + 1
    have hn (i) : 0 < n i := Nat.succ_pos _
    have ht : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ (u i)) hu
    have ha := tendsto_axial hν hS hp hn ht hl (m := n) one_pos
      (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hn i) : (0:ℝ) < n i).ne').symm)
    have hb := tendsto_axial hν hS hp hn ht hl (m := fun i => 2 * n i) two_pos
      (tendsto_const_nhds.congr fun i => by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hn i)).ne'])
    have hd := ha.div hb (mul_pos two_pos h₂).ne'
    rw [mul_div_mul_left _ _ two_ne_zero] at hd
    refine ((hd.log (div_pos h₁ h₂).ne').div_const (2 * Real.log 2)).congr fun i => ?_
    rw [Pi.div_apply, factor, mul_div_mul_left _ _ (pow_ne_zero 2
      (probeUnit ν S p (reciprocal (n i) (hn i))).property.ne')]
    rfl
  intro n l x hx
  have ha := vanishing hu
  have hk := axialUnit_kernel hν hS hp ha hl h₁ l hx
    (Magnetic.rounded_limit ha (Y := fun _ => x) tendsto_const_nhds)
  refine hk.congr fun i => ?_
  simp only [Function.comp_apply, sites, siteReading, dite_eq_left (Nat.succ_pos _),
    axialUnit, mesh, reciprocal]
  rw [meshRadius_reciprocal _ (Nat.succ_pos _)]

theorem samples (hQ : Q ∈ clusterLaws ν S p) : Samples ν Q := by
  obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
  exact ⟨u, hu, along hν hS hp h₁ hu hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
end
