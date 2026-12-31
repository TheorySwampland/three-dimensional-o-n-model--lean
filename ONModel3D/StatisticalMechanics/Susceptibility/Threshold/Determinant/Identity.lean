module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Peak
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The peak, exterior test, and four joint limits refer to the same
sequence of meshes. The only initial moment estimates here concern
the original insertion before dividing by its exterior norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter PhaseDiagram Synchronous Projection Direction QuantumFieldTheory.SpinField
open Decay.Tensor (corner)
open Planar.Scaling.Thermal
open Bond (width)
open scoped Topology

variable {β ρ B : ℝ} {F : ℕ → Frame} {s n J : ℕ → ℕ} {X : ℕ → Reading}
  {m l : Pair} {f h : Triple}

theorem mesh_ratio (s : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => (s i : ℝ) / mesh s n i) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp hn))
  intro i
  change (s i : ℝ) / mesh s n i ≤ 1 / ((2^(n i):ℕ):ℝ)
  by_cases hi : s i = 0
  · rw [hi, Nat.cast_zero, zero_div]
    positivity
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (mesh_pos (Nat.pos_of_ne_zero hi)))
    (by positivity), one_mul, mul_comm]
  exact_mod_cast Nat.mul_le_mul_right (s i)
    (Nat.le_mul_of_pos_left (2 ^ n i) (by decide : 0 < 4))

/-- The canonical peak normalization with the same radius as the
thermal field's unit sphere. -/
def insertion (ν : State) (s n : ℕ → ℕ) (X : ℕ → Reading) (i : ℕ) : Reading :=
  normalized ν (X i) (width 1 (mesh s n i))

theorem shifted_peak (h : Orbit.Peak (dyadic (XY.freeState β) s X) ((2:ℝ)^ρ) n)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hm : ∀ᶠ i in atTop, ∀ y, (F i).X y = Line.moveBy (corner (mesh s n i) y)
      (insertion (XY.freeState β) s n X i)) :
    Shifted F (mesh s n) s (insertion (XY.freeState β) s n X) :=
  ⟨mesh_ratio s h.scale, hx.mono fun _ hi => normalized_depends hi, hm⟩

theorem peak_identity [NonGaussian.IsBoundaryPhase β]
    (hν : Detect.Row β (XY.freeState β)) (hg : AxialPower β)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32) (hB : B < (2:ℝ)^ρ)
    (hs : Tendsto s atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hc : ∀ᶠ i in atTop, E (XY.freeState β) (X i) = 0 ∧ Positive (X i))
    (hi : Initial β s X)
    (hp : Orbit.Peak (dyadic (XY.freeState β) s X) ((2:ℝ)^ρ) n)
    (hm : ∀ᶠ i in atTop, ∀ y, (F i).X y = Line.moveBy (corner (mesh s n i) y)
      (insertion (XY.freeState β) s n X i))
    (hu : Scale β F (mesh s n)) (ht : Remote β F (mesh s n))
    (hy : Signal β F (mesh s n) J B) (hl : Limits β F m l f h) :
    ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z := by
  obtain ⟨_,_,_,hk⟩ := Moment.compare
  have hbound : Predictable β (mesh s n) (insertion (XY.freeState β) s n X) := by
    have he : insertion (XY.freeState β) s n X =
        fun i => (dyadic (XY.freeState β) s X i (n i))⁻¹ • X i := by
      funext i
      rw [insertion, normalized, mesh_D _ _ _ X]
    rw [he]
    exact Predictable.of_peak hν hρ hρ' hs hx hi hp
  exact local_identity hu hg hl (hy.vanishing hν.pos.le hB hs hp hc hm)
    ((shifted_peak hp hx hm).local hu.grow (hk hν) ht hbound)

theorem axial_power : AxialPower NonGaussian.betaChi := by
  obtain ⟨η,_,C,hη,_,_,hC,hg⟩ :=
    (Planar.Current.Twist.contact_bounds NonGaussian.Threshold.free_at_chi).growth
  exact ⟨η,C,hη,hC,fun _ _ hr h => (hg _ _ hr h).2.2.2⟩

theorem critical_identity
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32) (hB : B < (2:ℝ)^ρ)
    (hs : Tendsto s atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hc : ∀ᶠ i in atTop, E (XY.freeState NonGaussian.betaChi) (X i) = 0 ∧ Positive (X i))
    (hi : Initial NonGaussian.betaChi s X)
    (hp : Orbit.Peak (dyadic (XY.freeState NonGaussian.betaChi) s X) ((2:ℝ)^ρ) n)
    (hm : ∀ᶠ i in atTop, ∀ y, (F i).X y = Line.moveBy (corner (mesh s n i) y)
      (insertion (XY.freeState NonGaussian.betaChi) s n X i))
    (hu : Scale NonGaussian.betaChi F (mesh s n)) (ht : Remote NonGaussian.betaChi F (mesh s n))
    (hy : Signal NonGaussian.betaChi F (mesh s n) J B)
    (hl : Limits NonGaussian.betaChi F m l f h) :
    ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z :=
  peak_identity ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,rfl⟩
    axial_power hρ hρ' hB hs hx hc hi hp hm hu ht hy hl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
