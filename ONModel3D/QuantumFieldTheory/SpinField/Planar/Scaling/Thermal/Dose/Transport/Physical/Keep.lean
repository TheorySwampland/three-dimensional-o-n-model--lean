module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign
import Mathlib.Tactic.Ring

/-! The dilation, the conjugate heat and the radial contraction keep the nonnegative
vectors. Each inversion is a change of sign times an operator that keeps the cone, and
the signs commute with the dilation and with the heat. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

/-- A change of sign in the multipliers that preserves every disk. -/
private structure Sign (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (u : H →L[ℂ] H) : Prop where
  mem : u ∈ D
  square : u * u = 1
  adjoint : u.adjoint = u
  disks : ∀ r, 0 < r → ∀ A ∈ M (disc r), u * A * u ∈ M (disc r)

private theorem Sign.out {u : H →L[ℂ] H} (h : Sign M D u) {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H}
    (hA : A ∈ (M (disc r)).commutant) : u * A * u ∈ (M (disc r)).commutant := by
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg => ?_
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hA _ (h.disks r hr g hg)
  have e₁ : g * (u * A * u) = u * (u * g * u * A) * u := by
    simp only [← mul_assoc, h.square, one_mul]
  have e₂ : u * (A * (u * g * u)) * u = u * A * u * g := by
    simp only [mul_assoc, h.square, mul_one]
  rw [e₁, hc, e₂]

omit [CompleteSpace H] in
private theorem product_square {v w : H →L[ℂ] H} (hc : Commute v w) (hv : v * v = 1) (hw : w * w = 1) :
    v * w * (v * w) = 1 := by
  rw [mul_assoc, ← mul_assoc w, ← hc.eq, mul_assoc, hw, mul_one, hv]

/-- A sign that leaves a nonnegative vector nonnegative fixes it. -/
private theorem sign_fix (R : Round M D P) {u : H →L[ℂ] H} (h : Sign M D u) {x : H} (hx : x ∈ P) (hu : u x ∈ P) :
    u x = x := by
  obtain ⟨X, Y, ⟨B⟩⟩ := R.start
  obtain ⟨s, hs, he⟩ := sign_of_commute (u := B.flat u) (by rw [← B.flat_mul, h.square, B.flat_one])
    (by rw [B.flat_adjoint, h.adjoint]) (B.flat_cut R.abelian h.mem)
  obtain ⟨f, rfl⟩ := B.E.surjective x
  rw [← B.flat_apply] at hu ⊢
  have h₁ := (B.cone _).mp hu
  have h₂ := (B.cone _).mp hx
  rw [he] at h₁ ⊢
  congr 1
  obtain ⟨-, -, -, h₄⟩ := cut_split (μ := B.T.law) s hs
  have h₅ : Planar.Recovery.Plane.Arm.Product.cut B.T.law sᶜ hs.compl (sign s hs f) =
      -Planar.Recovery.Plane.Arm.Product.cut B.T.law sᶜ hs.compl f := DFunLike.congr_fun (sign_cut (μ := B.T.law) s hs).2.2.2 f
  have h₆ := cut_positive sᶜ hs.compl _ h₁
  have h₇ : Planar.Recovery.Plane.Arm.Product.cut B.T.law sᶜ hs.compl f = 0 := by
    refine zero_of_both (cut_positive sᶜ hs.compl _ h₂) ?_
    rw [← h₅]
    exact h₆
  have h₈ : Planar.Recovery.Plane.Arm.Product.cut B.T.law s hs f +
      Planar.Recovery.Plane.Arm.Product.cut B.T.law sᶜ hs.compl f = f := DFunLike.congr_fun h₄ f
  change Planar.Recovery.Plane.Arm.Product.cut B.T.law s hs f -
    Planar.Recovery.Plane.Arm.Product.cut B.T.law sᶜ hs.compl f = f
  rw [h₇, sub_zero]
  rwa [h₇, add_zero] at h₈

namespace Stage

variable (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
include S

private theorem inverse_fix (κ : ℝ) : flipped J C l κ Ω = Ω := by
  rw [flipped_apply, S.real Ω S.vacuum, S.fixed_flip, S.fixed]

/-- A sign that fixes the vacuum commutes with the dilation and with the heat. -/
private theorem sign_commute {u : H →L[ℂ] H} (h : Sign M D u) (hΩ : u Ω = Ω) :
    (∀ t x, u (l t x) = l t (u x)) ∧ ∀ a, 0 ≤ a → ∀ x, u (p a x) = p a (u x) := by
  let w : Motion H := Unitary.linearIsometryEquiv ⟨u, by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h.adjoint]
    exact ⟨h.square, h.square⟩⟩
  have hw (A : H →L[ℂ] H) : w.conjStarAlgEquiv.symm A = u * A * u := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (star u) (A (u x)) = u (A (u x))
    rw [ContinuousLinearMap.star_eq_adjoint, h.adjoint]
  refine S.rigid w hΩ fun ρ hρ => le_antisymm (fun A hA => ?_) fun A hA => ?_
  · rw [mem_conjugate, hw] at hA
    have h' := h.disks ρ hρ _ hA
    have e : u * (u * A * u) * u = A := by
      simp only [mul_assoc, h.square, mul_one]
      rw [← mul_assoc, h.square, one_mul]
    rwa [e] at h'
  · rw [mem_conjugate, hw]
    exact h.disks ρ hρ A hA

include g in
private theorem exists_sign (κ : ℝ) : ∃ u, Sign M D u ∧ Commute u (flipped J C l κ) ∧
    (∀ x ∈ P, (u * flipped J C l κ) x ∈ P) ∧ u Ω = Ω := by
  obtain ⟨u, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_turn (S.round.scale (Real.exp_pos κ)) (S.turns g κ)
  have hs : Sign M D u := ⟨h₁, h₂, h₃, fun r hr A hA => by
    have h := h₆ ((exp κ)⁻¹ * r) (mul_pos (inv_pos.mpr (Real.exp_pos κ)) hr) A
    rw [rescale_disc (Real.exp_pos κ), mul_inv_cancel_left₀ (Real.exp_pos κ).ne'] at h
    exact h hA⟩
  refine ⟨u, hs, h₄, h₅, sign_fix S.round hs S.vacuum ?_⟩
  have h := h₅ Ω S.vacuum
  change u (flipped J C l κ Ω) ∈ P at h
  rwa [S.inverse_fix] at h

include g in
/-- The dilation keeps the nonnegative vectors. -/
theorem scale_keeps (t : ℝ) {x : H} (hx : x ∈ P) : l t x ∈ P := by
  let κ := t / 4
  obtain ⟨u, hu, hc, hk, hΩ⟩ := S.exists_sign g 0
  obtain ⟨v, hv, hd, hj, hΩ'⟩ := S.exists_sign g κ
  let I := flipped J C l κ
  have T := S.turns g κ
  let v' := I * u * I
  have hI : I * I = 1 := S.flipped_square κ
  have hv' : Sign M D v' := by
    refine ⟨T.mult u hu.mem, ?_, ?_, fun r hr A hA => ?_⟩
    · calc
        _ = I * u * (I * I) * u * I := by simp only [v', mul_assoc]
        _ = I * (u * u) * I := by rw [hI, mul_one, mul_assoc I]
        _ = 1 := by rw [hu.square, mul_one, hI]
    · have hm (A B : H →L[ℂ] H) : (A * B).adjoint = B.adjoint * A.adjoint := ContinuousLinearMap.adjoint_comp A B
      change (I * u * I).adjoint = _
      rw [hm, hm, T.adjoint, hu.adjoint]
      exact (mul_assoc I u I).symm
    · let ρ := (exp κ)⁻¹ * r
      have hρ : 0 < ρ := mul_pos (inv_pos.mpr (Real.exp_pos κ)) hr
      have e : rescale (exp κ) M (disc ρ) = M (disc r) := by
        rw [rescale_disc (Real.exp_pos κ), mul_inv_cancel_left₀ (Real.exp_pos κ).ne']
      have h₁ := T.into ρ hρ A (e ▸ hA)
      rw [rescale_disc (Real.exp_pos κ)] at h₁
      have h₂ := hu.out (mul_pos (Real.exp_pos κ) (inv_pos.mpr hρ)) h₁
      rw [← rescale_disc (M := M) (Real.exp_pos κ)] at h₂
      have h₃ := T.back ρ⁻¹ (inv_pos.mpr hρ) _ h₂
      rw [inv_inv, e] at h₃
      have h₄ : I * (u * (I * A * I) * u) * I = v' * A * v' := by simp only [v', mul_assoc]
      rwa [h₄] at h₃
  let w := v * v'
  have hvv : Commute v v' :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (S.round.abelian hv'.mem) v hv.mem)
  have hw₂ : w * w = 1 := product_square hvv hv.square hv'.square
  have hw : ∀ s y, w (l s y) = l s (w y) := fun s y => by
    have h₁ : v' Ω = Ω := by
      change I (u (I Ω)) = Ω
      rw [S.inverse_fix, hΩ, S.inverse_fix]
    have h₂ := (S.sign_commute hv hΩ').1
    have h₃ := (S.sign_commute hv' h₁).1
    change v (v' (l s y)) = l s (v (v' y))
    rw [h₃, h₂]
  have hq {y : H} (hy : y ∈ P) : w (l (2 * κ) y) ∈ P := by
    have h₁ := hj _ (hk y hy)
    have h₂ : (v * I) ((u * flipped J C l 0) y) = w (l (2 * κ) y) := by
      have h₃ : l (2 * κ) y = I (flipped J C l 0 y) := by
        change _ = flipped J C l κ (flipped J C l 0 y)
        rw [flipped_apply, flipped_apply, mul_zero, l.zero]
        change _ = l (2 * κ) (J.act (C.act (J.act (C.act y))))
        rw [S.commute_flip, J.twice, C.twice]
      rw [h₃]
      change v (I (u (flipped J C l 0 y))) = v (I (u (I (I (flipped J C l 0 y)))))
      rw [show I (I (flipped J C l 0 y)) = flipped J C l 0 y from DFunLike.congr_fun hI _]
    rwa [h₂] at h₁
  have h := hq (hq hx)
  rw [← hw, show w (w (l (2 * κ) (l (2 * κ) x))) = l (2 * κ) (l (2 * κ) x) from DFunLike.congr_fun hw₂ _,
    Heats.dilate_add] at h
  rwa [show 2 * κ + 2 * κ = t by ring] at h

include g in
/-- The conjugate heat keeps the nonnegative vectors. -/
theorem push_keeps {b : ℝ} (hb : 0 ≤ b) {x : H} (hx : x ∈ P) : J.push (p b) x ∈ P := by
  obtain ⟨u, hu, hc, hk, hΩ⟩ := S.exists_sign g 0
  let I := flipped J C l 0
  have hI (y : H) : I y = J.act (C.act y) := by
    change flipped J C l 0 y = _
    rw [flipped_apply, mul_zero, l.zero]
    rfl
  have hII (y : H) : I (I y) = y := DFunLike.congr_fun (S.flipped_square 0) y
  have huu (y : H) : u (u y) = y := DFunLike.congr_fun hu.square y
  have hcy (y : H) : u (I y) = I (u y) := DFunLike.congr_fun hc.eq y
  have hreal {y : H} (hy : y ∈ P) : C.act (u y) = u y := by
    have h₁ : C.act (I (u y)) = I (u y) := by
      rw [← hcy]
      exact S.real _ (hk y hy)
    have h₂ : C.act (I (u y)) = I (C.act (u y)) := by rw [hI, hI, S.commute_flip]
    have h₃ := congrArg I (h₂.symm.trans h₁)
    rwa [hII, hII] at h₃
  have h₁ : J.act x = u (u (I x)) := by rw [huu, hI, S.real x hx]
  have h₂ := S.heat b hb _ (hk x hx)
  change J.act (p b (J.act x)) ∈ P
  rw [h₁, ← (S.sign_commute hu hΩ).2 b hb]
  have h₃ := hk _ h₂
  change u (I (p b (u (I x)))) ∈ P at h₃
  rw [hcy, hI] at h₃
  have h₄ : C.act (u (p b (u (I x)))) = u (p b (u (I x))) := hreal h₂
  rwa [h₄] at h₃

include g in
/-- The radial contraction keeps the nonnegative vectors. -/
theorem radial_keeps {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {x : H} (hx : x ∈ P) : radial J l p r x ∈ P := by
  have h : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith [hr.2]) (by linarith [hr.1])
  rw [radial_apply]
  exact S.push_keeps g h (S.scale_keeps g _ (S.heat _ h _ hx))

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
