module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Slice
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Positivity

/-! A split between two nested disks gives a finite approximation to the heated ball
by vectors with coefficients in the commutant of a small disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E}
    {B : Set (E →L[ℂ] E)} {J : Conjugation E}

open Equator.Loop.Time.Lower.Splitting
open UniqueCFT.Geometry.Wedge (conjugate_commutant mem_conjugate)

/-- Every pair of strictly nested disks admits a tensor representation. -/
@[expose] def SplitDisks (M : ℝ → VonNeumannAlgebra E) : Prop :=
  ∀ r s, 0 < r → r < s → ∃ e : E ≃ₗᵢ[ℂ] Product E,
    ∀ X ∈ M r, ∀ Y ∈ (M s).commutant, ∀ x, e (X (Y x)) = rep X Y (e x)

/-- It suffices to control a single projection on a finite list of vectors. -/
theorem pinch_of_control (hΩ : ‖Ω‖ = 1) (h : Heats J l p)
    (hd : ∀ t r, 0 < r → conjugate (l t) (M r) = M (Real.exp t * r))
    (hsplit : SplitDisks M) {q η : ℝ} (hq : 0 < q)
    (hc : ∃ (s : ℝ), 0 < s ∧ ∃ (n : ℕ) (ξ : Fin n → E) (δ : ℝ), 0 < δ ∧
      ∀ Q ∈ M s, IsStarProjection Q → (∀ i, ‖ξ i - Q (ξ i)‖ ≤ δ) →
        ∃ t, ∀ y, ‖y‖ ≤ 1 → ‖p 1 y - lowered l t Q (p 1 y)‖ ≤ η) :
    ∃ r, 0 < r ∧ ∃ (n : ℕ) (f : Fin n → E), ∀ y, ‖y‖ ≤ 1 →
      ∃ Z : Fin n → E →L[ℂ] E, (∀ k, Z k ∈ (M r).commutant ∧ ‖Z k‖ ≤ 1) ∧
        ‖p q y - ∑ k, Z k (f k)‖ ≤ η := by
  obtain ⟨s,hs,_,ξ,δ,hδ,hfix⟩ := hc
  obtain ⟨e,he⟩ := hsplit (s / 2) s (half_pos hs) (half_lt_self hs)
  obtain ⟨Q,n,f,_,hQs,hQq,hQn,hQc,hz⟩ := split_family e hΩ ξ hδ
  have hQ : Q ∈ M s := by
    rw [← (M s).commutant_commutant]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => (hQc Y ⟨Y,fun z => ?_⟩).symm
    simpa only [one_apply_eq_self] using he 1 (one_mem _) Y hY z
  obtain ⟨t,ht⟩ := hfix Q hQ ⟨hQq,hQs⟩ hQn
  let u := l (Real.log q + -t)
  let v := l (Real.log q)
  refine ⟨Real.exp (Real.log q + -t) * (s / 2),by positivity,n,fun k => u (f k),fun y hy => ?_⟩
  let x := v.symm y
  have hx : ‖x‖ ≤ 1 := (v.symm.norm_map y).trans_le hy
  let w := (l (-t)).symm (p 1 x)
  have hw : ‖w‖ ≤ 1 := ((l (-t)).symm.norm_map _).trans_le ((h.contract _ zero_le_one x).trans hx)
  obtain ⟨Z,hZ,hn⟩ := hz w
  refine ⟨fun k => u.conjStarAlgEquiv (Z k),fun k => ⟨?_,?_⟩,?_⟩
  · rw [← hd _ _ (half_pos hs), conjugate_commutant, mem_conjugate,
      StarAlgEquiv.symm_apply_apply]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun X hX => ((hn k).2 X ⟨X,fun z => ?_⟩).symm
    simpa only [one_apply_eq_self] using he X hX 1 (one_mem _) z
  · exact (StarAlgEquiv.norm_map _ _).trans_le ((hn k).1.trans hw)
  · have hz' : ∑ k, u.conjStarAlgEquiv (Z k) (u (f k)) = u (Q w) := by
      rw [hZ,map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,u.symm_apply_apply]
    have hp : v (p 1 x) = p q y := by
      rw [h.scale _ _ zero_le_one,Real.exp_log hq,mul_one,v.apply_symm_apply]
    have hu : u (Q w) = v (lowered l t Q (p 1 x)) := (Heats.dilate_add _ _ _).symm
    rw [hz',hu,← hp,← map_sub,v.norm_map]
    exact ht x hx

/-- The finite approximation for each positive time. -/
theorem Grain.pinch (G : Grain Ω l p M B) (h : Heats J l p) (hd : DenseRange (p 1))
    (hm : Monotone M) (hsplit : SplitDisks M) (q η : ℝ) (hq : 0 < q) (hη : 0 < η) :
    ∃ r, 0 < r ∧ ∃ (n : ℕ) (f : Fin n → E), ∀ y, ‖y‖ ≤ 1 →
      ∃ Z : Fin n → E →L[ℂ] E, (∀ k, Z k ∈ (M r).commutant ∧ ‖Z k‖ ≤ 1) ∧
        ‖p q y - ∑ k, Z k (f k)‖ ≤ η :=
  pinch_of_control G.unit h G.dilate hsplit hq (G.control h hd hm hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
