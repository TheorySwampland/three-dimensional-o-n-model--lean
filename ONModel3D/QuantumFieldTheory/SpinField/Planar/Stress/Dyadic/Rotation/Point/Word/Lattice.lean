module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Frame

/-!
# Returning the low spectral reading to integer coordinates

The full transfer chain is the lattice spin moment. At a positive
integer time gap the high spectral part is exponentially small. The
error telescopes over the ordered word, including all magnetic units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open NonGaussian (betaChi)
open Critical (spinMoment)
open MeasureTheory

def lattice (R : ℝ) (x : Site) : Position := fun i => (x i : ℂ) / R

namespace Frame

variable (P : Frame ν R A t j) {ι : Type*}

theorem step_le (u : Site) : ‖P.L.step u‖ ≤ 1 := by
  have h (m : ℕ) : ‖P.L.T ^ m‖ ≤ 1 := by
    induction m with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.L.T_norm).trans ih)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (P.L.U_norm _)).trans (h _))

theorem insert_le (hr : 0 ≤ R) (i : Fin 2) : ‖P.insert i‖ ≤ magneticUnit ν R := by
  rw [insert, norm_smul, Complex.norm_real, Real.norm_of_nonneg (magneticUnit_nonneg ν hr)]
  exact mul_le_of_le_one_right (magneticUnit_nonneg ν hr) (P.L.M_norm _)

theorem raw_chain (l : ι → Fin 2) (v : ι → Site) (p : List ι) :
    chain (P.insert ∘ l) (fun a b => P.L.step (v b - v a)) p =
      ((magneticUnit ν R : ℂ) ^ p.length) • P.L.word (p.map fun i => (l i, v i)) := by
  induction p with
  | nil => simp [Spectrum.Layer.word]
  | cons a p ih =>
    cases p with
    | nil => simp [Spectrum.Layer.word, insert]
    | cons c q =>
      rw [chain_pair, ih]
      simp only [List.map_cons, List.length_cons, pow_succ']
      rw [Spectrum.Layer.word]
      rw [mul_smul_comm, Function.comp_apply, insert, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem vac_le (Q : P.H →L[ℂ] P.H) : ‖⟪P.L.vac, Q P.L.vac⟫_ℂ‖ ≤ ‖Q‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [P.L.vac_norm, one_mul]
  exact (Q.le_opNorm _).trans_eq (by rw [P.L.vac_norm, mul_one])

theorem raw_sample (hν : IsFreeBoundaryState betaChi ν)
    (l : Fin n → Fin 2) (v : Fin n → Site) (e : Equiv.Perm (Fin n))
    (hs : ∀ i k : Fin n, i < k → v (e i) t < v (e k) t) :
    ⟪P.L.vac, chain (P.insert ∘ l) (fun a c => P.L.step (v c - v a))
        (List.ofFn e) P.L.vac⟫_ℂ =
      ((magneticUnit ν R ^ n * spinMoment ν l v : ℝ) : ℂ) := by
  let xs := (List.ofFn e).map fun i => (l i, v i)
  have hx : xs.Pairwise fun a c => a.2 t < c.2 t := by
    rw [List.pairwise_map, List.pairwise_ofFn]
    exact fun i k hi => hs i k hi
  have he (σ : SpinConfiguration 2) :
      Spectrum.evaluate xs σ = ∏ i, (σ (v i)).val (l i) := by
    rw [Spectrum.evaluate, List.map_map, List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp e (fun i => (σ (v i)).val (l i))
  rw [raw_chain, List.length_ofFn, smul_apply, inner_smul_right,
    Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg (_ * ·) ((P.L.word_moment hν xs hx).trans (by simp only [he, spinMoment]))

theorem lattice_link (u v : Site) :
    P.link 0 (lattice R u) (lattice R v) =
      P.D.transfer P.π 0 ((v t - u t : ℤ) / (R : ℂ))
        ((v j - u j : ℤ) / (R : ℂ)) ((v P.third - u P.third : ℤ) / (R : ℂ)) := by
  simp only [link, lattice, Int.cast_sub, sub_div]

theorem lattice_norm (hr : Cone.Range 3 R γ η 0) {u v : Site} (hu : u t < v t) :
    ‖P.link 0 (lattice R u) (lattice R v)‖ ≤ 1 := by
  have he : 0 ≤ ((v t : ℝ) - u t)/R := div_nonneg
    (sub_nonneg.mpr (Int.cast_le.mpr hu.le)) hr.hR.le
  have hc (i) : ((v i - u i : ℤ) / (R : ℂ)) = (((v i : ℝ) - u i) / R : ℝ) := by
    push_cast
    rfl
  rw [lattice_link, hc, hc, hc]
  refine P.D.norm_transfer_le P.π hr.hC hr.hR ?_ hr.hb ?_
  · simpa [Cone.time, Cone.space] using (div_nonneg he (show 0 ≤ (2:ℝ) by norm_num))
  · simpa [Cone.time] using (div_nonneg he (show 0 ≤ (16:ℝ) by norm_num))

theorem lattice_error (hν : IsFreeBoundaryState betaChi ν)
    (hr : Cone.Range 3 R γ η 0) (l : Fin n → Fin 2) (v : Fin n → Site)
    (e : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0 < u)
    (ht : ∀ i k : Fin n, i < k → u ≤ (v (e k) t : ℝ) - v (e i) t) :
    ‖P.sample l (lattice R ∘ v) 0 (List.ofFn e) -
      ((magneticUnit ν R ^ n * spinMoment ν l v : ℝ) : ℂ)‖ ≤
        (n : ℝ) * magneticUnit ν R ^ n * exp (-u * R^(-(1/4:ℝ))) := by
  have hs (i k : Fin n) (hi : i < k) : v (e i) t < v (e k) t :=
    Int.cast_lt.mp (sub_pos.mp (hu.trans_le (ht i k hi)))
  rw [← P.raw_sample hν l v e hs, sample, ← inner_sub_right,
    ← sub_apply]
  refine (P.vac_le _).trans ?_
  have hh := chain_error (A := P.insert ∘ l) (p := List.ofFn e)
    (T := fun i k => P.link 0 (lattice R (v i)) (lattice R (v k)))
    (S := fun i k => P.L.step (v k - v i)) (magneticUnit_nonneg ν hr.hR.le)
    (Real.exp_pos (-u * R^(-(1/4:ℝ)))).le (fun i _ => P.insert_le hr.hR.le _)
    (List.pairwise_ofFn.mpr fun i k hi => P.lattice_norm hr (hs i k hi))
    (List.pairwise_ofFn.mpr fun _ _ _ => P.step_le _) (List.pairwise_ofFn.mpr (by
      intro i k hi
      rw [norm_sub_rev, lattice_link]
      have he := P.cut.error (v (e k) - v (e i)) (sub_nonneg.mpr (hs i k hi).le)
      refine he.trans (Real.exp_le_exp.mpr ?_)
      rw [Pi.sub_apply, Int.cast_sub]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (ht i k hi)) (by have := hr.hR; positivity)))
  rw [List.length_ofFn] at hh
  exact hh

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
