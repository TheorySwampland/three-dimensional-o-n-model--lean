module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Propagation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Enlarge
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Interpolate
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Second

/-! Two uses of magnetic prediction at different starting radii. A
bounded initial prediction gives uniform high moments. Smallness of
the projection beyond a ball then gives a vanishing terminal moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Detect (Row)
open Heated.Rigid.Truncate (high high_nonneg)
open Synchronous (Reading)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {β : ℝ} {ν : Law} [NonGaussian.IsBoundaryPhase β]
    {b : Bool} {d : Fin 3} {B : ι → Reading} {s n : ι → ℕ} {P p K : ℕ}

theorem WallPower.uniform (hw : WallPower β ν b) (hν : Row β ν)
    (ha : Determinant.AxialPower β) (hP : 128 ≤ P) (hK : 0 < K)
    (hs : Tendsto s l atTop) (hsig : ∀ᶠ i in l, Signed b d (B i))
    (hx : ∀ᶠ i in l, DependsOn (B i) (box (K*s i) : Set Site))
    (hi : ∃ C : ℝ, ∀ᶠ i in l, high β P (B i) (K*s i) ≤ C) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ r : ℕ, K*s i ≤ r →
      high β P (B i) r ≤ C * weight ν b (s i) r := by
  obtain ⟨C,hC,hc⟩ := hw.propagate hν ha hP
  obtain ⟨M,hM⟩ := growth hν.free ha
  obtain ⟨D,hd⟩ := hi
  have hm := hM.pos
  have htop := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (s i) hK) hs
  refine ⟨C * (M * (K:ℝ)^(7/4:ℝ)) * D,?_⟩
  filter_upwards [hs.eventually_gt_atTop 0,htop.eventually hc,hsig,hx,hd]
    with i hsi hci hsig' hx' hd' r hr
  have h₁ := hM.enlarge hν.free b hK hsi r
  have h₂ := weight_nonneg ν b (s i) r
  refine (hci d _ hsig' hx' r hr).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le) hd' (high_nonneg ..)
    (by positivity)).trans_eq ?_
  ring

/-- The fixed starting multiple K is independent of the enlargement
index in the iterated limit. The latter can be chosen arbitrarily large. -/
theorem WallPower.vector (hw : WallPower β ν b) (hν : Row β ν)
    (ha : Determinant.AxialPower β) (hP : 128 ≤ P) (hp : 0 < p) (hle : 2*p ≤ P)
    (hK : 0 < K) (hs : Tendsto s l atTop) (hn : ∀ j : ℕ, ∀ᶠ i in l, j*s i ≤ n i)
    (hsig : ∀ᶠ i in l, Signed b d (B i))
    (hx : ∀ᶠ i in l, DependsOn (B i) (box (K*s i) : Set Site))
    (hi : ∃ C : ℝ, ∀ᶠ i in l, high β P (B i) (K*s i) ≤ C)
    (ht : Tendsto (fun q : ℕ × ι =>
      Projection.D ν (B q.2) ((q.1*s q.2 : ℕ):ℝ) / weight ν b (s q.2) (q.1*s q.2))
      (atTop.curry l) (𝓝 0)) :
    Tendsto (fun i => high β p (B i) (n i) / weight ν b (s i) (n i)) l (𝓝 0) := by
  obtain ⟨M,hM⟩ := growth hν.free ha
  obtain ⟨C,hc⟩ := hw.uniform hν ha hP hK hs hsig hx hi
  have hs' := hs.eventually_gt_atTop 0
  have hq : ∀ᶠ q : ℕ × ι in atTop.curry l,
      0 < q.1 ∧ 0 < s q.2 ∧ K * s q.2 ≤ 2*q.1*s q.2 := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact hs'.mono fun i hi => ⟨hK.trans_le hk,hi,Nat.mul_le_mul_right _
      (by omega : K ≤ 2*k)⟩
  have hx' : ∀ᶠ q : ℕ × ι in atTop.curry l,
      DependsOn (B q.2) (box (2*q.1*s q.2) : Set Site) := by
    have h : ∀ᶠ q : ℕ × ι in atTop.curry l,
        DependsOn (B q.2) (box (K*s q.2) : Set Site) :=
      eventually_curry_iff.mpr (.of_forall fun _ => hx)
    exact (h.and hq).mono fun _ h' =>
      h'.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset h'.2.2.2))
  refine high_zero (w := fun i => weight ν b (s i) (n i)) hp hle ?_ ?_
    (hw.second hν.free hs' hn hsig hx' ?_)
  · exact (hs'.and (hn K)).mono fun _ h =>
      weight_pos hν.free b h.1 ((Nat.mul_pos hK h.1).trans_le h.2)
  · exact ⟨C,(hc.and (hn K)).mono fun _ h => h.1 _ h.2⟩
  refine Reverse.vector (w := fun i => weight ν b (s i)) hν hs' ?_ ?_ hx' ?_
    (by omega : 12 ≤ P) ht
  · exact hq.mono fun _ h => ⟨weight_pos hν.free b h.2.1 (Nat.mul_pos h.1 h.2.1),
      weight_pos hν.free b h.2.1 ((Nat.mul_pos hK h.2.1).trans_le h.2.2)⟩
  · refine ⟨M * (2:ℝ)^(7/4:ℝ),hq.mono fun q h => ?_⟩
    rw [Nat.mul_assoc]
    exact hM.double b _ (Nat.mul_pos h.1 h.2.1)
  · refine ⟨C,eventually_curry_iff.mpr ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    exact hc.mono fun _ h => h _ (Nat.mul_le_mul_right _ (by omega : K ≤ 2*k))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
