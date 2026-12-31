module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the strict even gain independently of both the lattice scale
and the displacement in the annulus. The two local predictions
are taken before multiplying the scalar probes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical NonGaussian MeasureTheory Filter Real Set Stress.Fixed
open Construction.Mesh
open Gap.Infinity (mean_price reduced reduced_mean reduced_support reduced_invariant
  reduced_bounded reduced_price)
open Thermal.Exclusion.Wall.Prediction (pin)
open QFTInfra.LatticeMaximalCorrelation (shift)

structure EvenWall (ν : ProbabilityMeasure (SpinConfiguration 2)) where
  k : ℕ
  N : ℕ
  p : ℝ
  C : ℝ
  D : ℝ
  large : 1 ≤ k
  start : 1 ≤ N
  power : p ∈ Ioc 1 2
  price : 0 < C
  base : 0 < D
  estimate : ∀ {n : ℕ} {z : Site} {X : Observable}, N ≤ n → z ∈ Count.annulus n →
    IsScalarProbe X → DependsOn X (box n : Set Site) →
    let Y := shift z X * X
    |∫ σ, Y σ ∂ν.toMeasure| ≤ D * (prediction X n)^2 ∧
    IsBoundedObservable (Grid.centered ν Y) ∧
    DependsOn (Grid.centered ν Y) (box (4096*n) : Set Site) ∧
    ∀ L : ℕ, k*(4096*n) ≤ L →
      prediction (Grid.centered ν Y) L ≤
        C * (((4096*n : ℕ) : ℝ) / L)^p * (prediction X n)^2

theorem evenWall {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) : Nonempty (EvenWall ν) := by
  obtain ⟨q,B,k,hq,hB,hk,hg⟩ := Gap.Infinity.gain hν Current.bounded_twist
  obtain ⟨D,hD,hd⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨T,hT,ht⟩ := pin Current.bounded_twist
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨⟨k,max 1 N,min q 2,B*((1+D)*T^2),D*T^2,hk,le_max_left ..,
    ⟨lt_min hq (by norm_num),min_le_right ..⟩,by positivity,by positivity,?_⟩⟩
  intro n z X hn hz hx hs Y
  have hn' : 1 ≤ n := (le_max_left ..).trans hn
  have hn₀ : N ≤ n := (le_max_right ..).trans hn
  have hz' := (Count.mem_annulus.mp hz).1
  have hy : DependsOn Y (box (4096*n) : Set Site) := fun _ _ e =>
    congrArg₂ (· * ·) (Count.local_shift hn' hz' hs e)
      (dependsOn_box_mono (by omega : n ≤ 4096*n) hs e)
  have ha := Count.scalar_shift hn' hz' hs hx
  have hy' : IsScalarProbe Y :=
    ⟨ha.bounded.mul hx.bounded,⟨_,hy⟩,fun O σ τ he =>
      congrArg₂ (· * ·) (ha.orthogonal O σ τ he) (hx.orthogonal O σ τ he)⟩
  have hp := Rigid.Special.Source.Flux.two_price hT ht hn' le_rfl hz
    hx.bounded hx.bounded hs hs
  change prediction Y (4096*n) ≤ _ at hp
  have he : Grid.centered ν Y = reduced ν Y := by rw [reduced,hy'.internalAverage_eq]
  rw [he]
  refine ⟨(mean_price hd (by omega : 2 ≤ 4096*n) hy'.bounded hy).trans
    ((mul_le_mul_of_nonneg_left hp hD.le).trans_eq (by ring)),reduced_bounded ν hy'.bounded,
    reduced_support ν hy,fun L hL => ?_⟩
  have hb := (reduced_price hd hD (by omega : 2 ≤ 4096*n) hy'.bounded hy).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have hg' := hN (4096*n) (by omega) _ (reduced_bounded ν hy'.bounded)
    (reduced_support ν hy) (reduced_invariant ν hy'.cylinder)
    (reduced_mean ν hy'.bounded) L hL
  have hl : 4096*n ≤ L := (Nat.le_mul_of_pos_left _ hk).trans hL
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hr : (((4096*n:ℕ):ℝ)/L)^q ≤ (((4096*n:ℕ):ℝ)/L)^min q 2 :=
    rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hL').mpr (by exact_mod_cast hl)) (min_le_left ..)
  exact hg'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hr hB.le) hb
    (prediction_nonneg ..) (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
