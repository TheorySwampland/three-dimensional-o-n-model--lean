module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Probe
import UniqueCFT.Conformal.Tube.Ordered

/-! In the axial unit a fixed pair can be removed at no loss.
Thus even an arbitrarily sparse unbounded set of even orders
determines the entire probe law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open Sparse (Agree)
open scoped Topology

namespace Sparse

variable {n m : ℕ} {P Q : FieldLaw 2} {M N : MomentFamily 2}
    {W V : JointDistribution 2 (Fin 2)} {K L : Kernel 2}
    (hr : Reconstructs P M W) (hk : RepresentsSeparated M K)
    (ht : Reconstructs Q N V) (hl : RepresentsSeparated N L)
    (hu : K 2 ![0,0] ![0, Pi.single 0 1] = 1)
    (hv : L 2 ![0,0] ![0, Pi.single 0 1] = 1)

include hr hk ht hl hu hv

theorem down (h : Agree K L (n+2)) : Agree K L n := by
  intro l x hx
  have hy : Function.Injective (![0, Pi.single 0 1] : Config 2 2) := by
    apply Matrix.injective_pair_iff_ne.mpr
    intro he
    simpa using congrFun he 0
  have he := product_eq hr hk ht hl h l ![0,0] hx hy
  erw [hu, hv, mul_one, mul_one] at he
  exact he

theorem descend (hn : n ≤ m) (h : Agree K L (m+m)) : Agree K L (n+n) := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [show m.succ+m.succ = m+m+2 by omega] at h
    exact ih (down hr hk ht hl hu hv h)

end Sparse

theorem Growth.eq_of_sparse {ν : State} {η : ℝ} {S : LatticeFamily} {p : RealTest}
    {P Q : FieldLaw 2} (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p)
    (hQ : Q ∈ clusterLaws ν S p)
    (he : ∃ᶠ m in atTop, Agree (normalizedKernel P) (normalizedKernel Q) (m+m)) : P = Q := by
  have hu := hg.unit hν hS hp hP
  have hv := hg.unit hν hS hp hQ
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  obtain ⟨_, _, ht, hl⟩ := normalized_reconstruction hν hS hp hQ hv
  apply hg.eq_of_normalized hν hS hp hP hQ
  intro n _ hn l
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨m, hm, hk'⟩ := (he.and_eventually (eventually_ge_atTop k)).exists
  have ha := Sparse.descend hr hk ht hl (normalized_axis hν hS hp hP hu)
    (normalized_axis hν hS hp hQ hv) hk' hm
  obtain ⟨x, hx⟩ := ordered_nonempty (k+k)
  refine ⟨x, ordered_injective hx, ?_⟩
  filter_upwards [(ordered_open _).eventually_mem hx] with y hy
  exact ha l y (ordered_injective hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
