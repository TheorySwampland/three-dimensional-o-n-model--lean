module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Capture
import UniqueCFT.Analysis.Modular.Exchange
import Mathlib.Tactic.Linarith

/-! The inversion and the dilation normalize the multipliers as soon as they do so on the
vacuum orbit of the multipliers. A moved local multiplier commutes with the restrictions
of both sides of a board whose holes meet the region that the moved operator does not see. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular (Cyclic)
open Planar.Recovery.Plane.Arm.Product (cut)
open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem bounded {O : Set ℂ} (h : Bornology.IsBounded O) : ∃ r : ℝ, 0 < r ∧ O ⊆ disc r := by
  obtain ⟨r, hr⟩ := h.subset_ball 0
  exact ⟨max r 1, lt_max_of_lt_right one_pos, hr.trans (Metric.ball_subset_ball (le_max_left _ _))⟩

private theorem outside {A B : VonNeumannAlgebra H} (h : A ≤ B) : B.commutant ≤ A.commutant := fun _ hx =>
  VonNeumannAlgebra.mem_commutant_iff.mpr fun Z hZ => VonNeumannAlgebra.mem_commutant_iff.mp hx Z (h hZ)

/-- A local net with boards at all places and local multipliers. -/
structure Room (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (P : Set H) (Ω : H) : Prop where
  masa : D.commutant = D
  mono : Monotone M
  apart : ∀ O O', IsOpen O → IsOpen O' → Disjoint O O' → M O ≤ (M O').commutant
  cyclic : ∀ O, IsOpen O → O.Nonempty → Cyclic (M O) Ω
  boards : ∀ b x, 0 < b → b < ‖x‖ → ∃ X Y, Nonempty (Board M D P X Y) ∧ disc b ⊆ X ∧ IsOpen Y ∧ x ∈ Y
  localize : ∀ X : H →L[ℂ] H, (∀ O : Set ℂ, IsOpen O → Bornology.IsBounded O →
    ∀ A ∈ M O, A ∈ D → Commute X A) → X ∈ D.commutant

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

namespace Room
variable (T : Room M D P Ω)
include T

private theorem same {O : Set ℂ} (hO : IsOpen O) (hn : O.Nonempty) {Q B : H →L[ℂ] H} (hQ : Q ∈ (M O).commutant)
    (hB : B ∈ (M O).commutant) (h : Q (B Ω) = B (Q Ω)) : Commute Q B := by
  have hc : Cyclic (M O).commutant.commutant Ω := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact T.cyclic O hO hn
  exact UniqueCFT.Modular.eq_of_vacuum hc (mul_mem hQ hB) (mul_mem hB hQ) h

/-- An operator that does not see two small regions, one in each hole of a board, and
commutes with the multipliers on the vacuum is a multiplier. -/
theorem capture {Q : H →L[ℂ] H} (hQ : ∀ B ∈ D, Q (B Ω) = B (Q Ω)) {b : ℝ} (hb : 0 < b) {x : ℂ} (hx : b < ‖x‖)
    (h₁ : ∃ O, IsOpen O ∧ O.Nonempty ∧ O ⊆ disc b ∧ Q ∈ (M O).commutant)
    (h₂ : ∀ Y, IsOpen Y → x ∈ Y → ∃ O, IsOpen O ∧ O.Nonempty ∧ O ⊆ Y ∧ Q ∈ (M O).commutant) : Q ∈ D := by
  obtain ⟨X, Y, ⟨B⟩, hX, hY, hm⟩ := T.boards b x hb hx
  obtain ⟨O, hO, hn, hs, hq⟩ := h₁
  obtain ⟨O', hO', hn', hs', hq'⟩ := h₂ Y hY hm
  refine B.capture T.masa (fun s hs₁ => ?_) fun s hs₁ => ?_
  · exact T.same hO' hn' hq' (outside (T.mono hs') (B.first s hs₁)) (hQ _ (B.cuts _ _))
  · exact T.same hO hn hq (outside (T.mono (hs.trans hX)) (B.second s hs₁))
      (hQ _ (B.cuts _ _))

/-- A multiplicative involution of operators keeps the multipliers when it keeps the local ones. -/
private theorem spread {F F' : (H →L[ℂ] H) → H →L[ℂ] H} (hF : ∀ A B, F (A * B) = F A * F B) (hb : ∀ A, F (F' A) = A)
    (h : ∀ O : Set ℂ, IsOpen O → Bornology.IsBounded O → ∀ A ∈ M O, A ∈ D → F' A ∈ D) {Z : H →L[ℂ] H} (hZ : Z ∈ D) :
    F Z ∈ D := by
  rw [← T.masa]
  refine T.localize _ fun O hO hB A hA hD => ?_
  have h₁ : Z * F' A = F' A * Z := VonNeumannAlgebra.mem_commutant_iff.mp (T.masa.ge hZ) (F' A) (h O hO hB A hA hD) |>.symm
  change F Z * A = A * F Z
  rw [← hb A, ← hF, h₁, hF]

variable (S : Stage M D P Ω J C l p)
include S

/-- The inversion and the dilation normalize the multipliers. -/
theorem geometric (hf : ∀ A ∈ D, ∀ B ∈ D, J.push (C.push A) (B Ω) = B (J.push (C.push A) Ω))
    (hs : ∀ t, ∀ A ∈ D, ∀ B ∈ D, (l t).conjStarAlgEquiv A (B Ω) = B ((l t).conjStarAlgEquiv A Ω)) :
    Geometric D J C l := by
  constructor
  · intro Z hZ
    refine T.spread (F := fun A => J.push (C.push A)) (F' := fun A => J.push (C.push A))
      (fun A B => by rw [C.push_mul, J.push_mul]) (fun A => ?_) (fun O hO hB A hA hD => ?_) hZ
    · refine ContinuousLinearMap.ext fun x => ?_
      change J.act (C.act (J.act (C.act (A (C.act (J.act (C.act (J.act x)))))))) = A x
      rw [S.commute_flip, J.twice, C.twice, S.commute_flip, C.twice, J.twice]
    · obtain ⟨r, hr, hO'⟩ := bounded hB
      have h₁ : C.push A ∈ M (disc r) := by
        have h₂ := T.mono hO' hA
        rwa [← S.past r hr] at h₂
      have h₂ := S.flip_out hr h₁
      have hr' : 0 < r⁻¹ := inv_pos.mpr hr
      have hsub {O : Set ℂ} (h : O ⊆ disc r⁻¹) : J.push (C.push A) ∈ (M O).commutant :=
        outside (T.mono h) h₂
      have hx : ‖(((3 / 4) * r⁻¹ : ℝ) : ℂ)‖ = (3 / 4) * r⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine T.capture (hf A hD) (b := r⁻¹ / 2) (by positivity) (x := (((3 / 4) * r⁻¹ : ℝ) : ℂ))
        (by rw [hx]; linarith) ⟨disc (r⁻¹ / 2), Metric.isOpen_ball, ⟨0, Metric.mem_ball_self (by positivity)⟩, subset_rfl,
          hsub (Metric.ball_subset_ball (by linarith))⟩ fun Y hY hm => ?_
      refine ⟨Y ∩ disc r⁻¹, hY.inter Metric.isOpen_ball, ⟨_, hm, ?_⟩, inter_subset_left, hsub inter_subset_right⟩
      change _ ∈ Metric.ball 0 _
      rw [mem_ball_zero_iff, hx]
      linarith
  · intro t Z hZ
    refine T.spread (F := (l t).conjStarAlgEquiv) (F' := (l (-t)).conjStarAlgEquiv)
      (fun A B => map_mul _ _ _) (fun A => ?_) (fun O hO hB A hA hD => ?_) hZ
    · have h := flow_back l (-t) A
      rwa [neg_neg] at h
    · obtain ⟨r, hr, hO'⟩ := bounded hB
      have h₂ := S.moved (-t) hr (T.mono hO' hA)
      let q := Real.exp (-t) * r
      have hq : 0 < q := by positivity
      have hsub {O : Set ℂ} (ho : IsOpen O) (h : Disjoint (disc q) O) :
          (l (-t)).conjStarAlgEquiv A ∈ (M O).commutant := T.apart _ _ Metric.isOpen_ball ho h h₂
      have hout : Disjoint (disc q) (Metric.closedBall 0 q)ᶜ :=
        disjoint_compl_right_iff_subset.mpr Metric.ball_subset_closedBall
      have hx (c : ℝ) (hc : 0 ≤ c) : ‖((c * q : ℝ) : ℂ)‖ = c * q := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hm (c : ℝ) (hc : 1 < c) : ((c * q : ℝ) : ℂ) ∈ (Metric.closedBall 0 q)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, hx c (by linarith), not_le]
        nlinarith
      refine T.capture (hs (-t) A hD) (b := 3 * q) (by positivity) (x := ((4 * q : ℝ) : ℂ))
        (by rw [hx 4 (by norm_num)]; linarith)
        ⟨disc (3 * q) ∩ (Metric.closedBall 0 q)ᶜ, Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl,
          ⟨((2 * q : ℝ) : ℂ), ?_, hm 2 (by norm_num)⟩, inter_subset_left,
          hsub (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl) (hout.mono_right inter_subset_right)⟩
        fun Y hY hy => ⟨Y ∩ (Metric.closedBall 0 q)ᶜ, hY.inter Metric.isClosed_closedBall.isOpen_compl,
          ⟨_, hy, hm 4 (by norm_num)⟩, inter_subset_left,
          hsub (hY.inter Metric.isClosed_closedBall.isOpen_compl) (hout.mono_right inter_subset_right)⟩
      change _ ∈ Metric.ball 0 _
      rw [mem_ball_zero_iff, hx 2 (by norm_num)]
      linarith

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
