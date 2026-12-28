module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! Same-color Wick comparison at distinct positions, at every
order. Each contraction uses two different slots. Thus shrinking the
bumps requires no bound on their individual variances. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open NonGaussian.Pairing
open Collision.Split (bump bump_at)
open Equator.Magnetic (kernel)
open scoped Topology

variable {n : ℕ} {Q : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}

private theorem contractions {C : ℕ → Fin n → Fin n → ℝ} {D : Fin n → Fin n → ℝ}
    (h : ∀ i j, i ≠ j → Tendsto (fun k => C k i j) atTop (𝓝 (D i j)))
    (s : Finset (Fin n)) :
    Tendsto (fun k => pairSum (C k) s) atTop (𝓝 (pairSum D s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · simp only [he,pairSum_empty]
      exact tendsto_const_nhds
    have hi := s.min'_mem hs
    simp only [pairSum_step _ hi s.min'_le]
    exact tendsto_finsetSum _ fun j hj =>
      (h _ j (Finset.mem_erase.mp hj).1.symm).mul (ih _ (erase_pair_ssubset hi j))

theorem word_wick (hm : RepresentsMoments Q M) (hk : RepresentsSeparated M K)
    (hw : WordBound Q) (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    0 ≤ K n l x ∧ K n l x ≤ pairSum (sameColor l (fun i j =>
      K 2 ![0,0] ![x i,x j])) Finset.univ := by
  let F (k : ℕ) (i : Fin n) := bump (x i) k
  have ht := FirstZero.Ball.word_limit hm hk l hx (F := F) Rotation.radius_tendsto
    (fun k i => bump_at (x i) k)
  have hh (k) := hw.comparison l (f := F k) fun i => (bump_at (x i) k).nonneg
  refine ⟨ge_of_tendsto' ht (fun k => (hh k).1), le_of_tendsto_of_tendsto ht
    (contractions (C := fun k => sameColor l (axisKernel Q (F k))) ?_ _)
      (Eventually.of_forall fun k => (hh k).2)⟩
  intro i j hij
  by_cases he : l i = l j
  · simp only [sameColor, he, ite_true]
    have hu := FirstZero.Ball.word_limit hm hk ![0,0] (Matrix.injective_pair_iff_ne.mpr (hx.ne hij))
      (F := fun k => ![bump (x i) k, bump (x j) k]) Rotation.radius_tendsto (by
        intro k p
        fin_cases p <;> exact bump_at _ _)
    simpa only [FirstZero.Ball.RealWord,mixedMoment,axisKernel,Fin.prod_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,F] using! hu
  simp only [sameColor,he,ite_false]
  exact tendsto_const_nhds

theorem word_zero_of_contact {ν : Collision.State} {S : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hz : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0)
    (hn : 0 < n) (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    kernel Q n l x = 0 := by
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  obtain ⟨hp,hu⟩ := word_wick hm.1 hk (Bond.cluster_wick hν hS hf hQ) l x hx
  refine le_antisymm (hu.trans_eq ?_) hp
  let i : Fin n := ⟨0,hn⟩
  rw [pairSum_step _ (Finset.mem_univ i) (fun j _ => show 0 ≤ j.val from Nat.zero_le _)]
  apply Finset.sum_eq_zero
  intro j hj
  have hi := (Finset.mem_erase.mp hj).1.symm
  simp [sameColor]
  exact fun _ => Or.inl (hz _ _ (hx.ne hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
