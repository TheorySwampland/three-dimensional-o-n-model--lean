module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Agreement
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

/-! The space of ordered pairs of distinct points is connected.
Shrinking holes makes their unitary locally constant on this space. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical Metric Set

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {a : Face μ H} {b : Face μ K} {X Y : Set ℂ} {U V : H ≃ₗᵢ[ℂ] K}

/-- Each sufficiently separated pair of balls has a chart inside the fourfold balls. -/
def Atlas (a : Face μ H) (b : Face μ K) : Prop :=
  ∀ x y : ℂ, ∀ d : ℝ, 0 < d → 8*d ≤ dist x y →
    ∃ X Y U, IsOpen X ∧ IsOpen Y ∧ ball x d ⊆ X ∧ ball y d ⊆ Y ∧
      X ⊆ ball x (4*d) ∧ Y ⊆ ball y (4*d) ∧ Agreement a b U X Y

/-- After transport, all sufficiently separated balls commute. -/
def Locality (a : Face μ H) (b : Face μ K) (U : H ≃ₗᵢ[ℂ] K) : Prop :=
  ∀ x y : ℂ, ∀ d : ℝ, 0 < d → 8*d ≤ dist x y → Opposed a b U (ball x d) (ball y d)

theorem Locality.symm (h : Locality a b U) : Locality b a U.symm :=
  fun x y d hd hxy => (h y x d hd (by rwa [dist_comm])).symm

private theorem Atlas.shrink (h : Atlas a b) {x y : ℂ} (hne : x ≠ y)
    (ho : IsOpen X) (ho' : IsOpen Y) (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ A B W, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ A ⊆ X ∧ B ⊆ Y ∧ Agreement a b W A B := by
  obtain ⟨r, hr, hrX⟩ := isOpen_iff.mp ho x hx
  obtain ⟨s, hs, hsY⟩ := isOpen_iff.mp ho' y hy
  let d := min (min r s) (dist x y) / 8
  have hd : 0 < d := div_pos (lt_min (lt_min hr hs) (dist_pos.mpr hne)) (by norm_num)
  have hm : 8*d ≤ min (min r s) (dist x y) := by unfold d; linarith
  obtain ⟨A, B, W, ha, hb, ha', hb', haX, hbY, hw⟩ := h x y d hd (le_min_iff.mp hm).2
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (le_min_iff.mp hm).1
  exact ⟨A, B, W, ha, hb, ha' (mem_ball_self hd), hb' (mem_ball_self hd),
    haX.trans ((ball_subset_ball (by linarith)).trans hrX),
    hbY.trans ((ball_subset_ball (by linarith)).trans hsY), hw⟩

private theorem Atlas.overlap (h : Atlas a b) {x y : ℂ} (hne : x ≠ y)
    {A B : Set ℂ} (ho : IsOpen X) (ho' : IsOpen Y) (ha : IsOpen A) (hb : IsOpen B)
    (hx : x ∈ X ∩ A) (hy : y ∈ Y ∩ B) (hu : Agreement a b U X Y) (hv : Agreement a b V A B) :
    U = V := by
  obtain ⟨_, _, _, _, _, _, _, h₁, h₂, hw⟩ := h.shrink hne (ho.inter ha) (ho'.inter hb) hx hy
  exact (hw.nested hu (h₁.trans inter_subset_left) (h₂.trans inter_subset_left)).symm.trans
    (hw.nested hv (h₁.trans inter_subset_right) (h₂.trans inter_subset_right))

/-- A single unitary gives the exterior events and the commutation relations everywhere. -/
theorem Atlas.unitary (h : Atlas a b) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U a.Ω = b.Ω ∧ (∀ x, U x ∈ b.cone ↔ x ∈ a.cone) ∧
      Locality a b U ∧ ∀ Z : Set ℂ, IsOpen Z → Z.Nonempty → Carries a b U Z := by
  let y (p : ℂ × ℂˣ) : ℂ := p.1 + (p.2 : ℂ)
  have hy : Continuous y := continuous_fst.add (Units.continuous_val.comp continuous_snd)
  have hn (p : ℂ × ℂˣ) : p.1 ≠ y p := by simp [y]
  choose A B W hA hB hx hy' _ _ hw using fun p => h.shrink (hn p)
    isOpen_univ isOpen_univ (mem_univ _) (mem_univ _)
  have hl : IsLocallyConstant W := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun p => ?_
    refine ⟨Prod.fst ⁻¹' A p ∩ y ⁻¹' B p, ((hA p).preimage continuous_fst).inter ((hB p).preimage hy),
      ⟨hx p, hy' p⟩, fun q hq => ?_⟩
    exact h.overlap (hn q) (hA q) (hB q) (hA p) (hB p)
      ⟨hx q, hq.1⟩ ⟨hy' q, hq.2⟩ (hw q) (hw p)
  let p : ℂ × ℂˣ := (0, 1)
  refine ⟨W p, (hw p).vacuum, (hw p).cone, ?_, ?_⟩
  · intro x z d hd hxz
    have hne : x ≠ z := dist_pos.mp (by linarith)
    let q : ℂ × ℂˣ := (x, Units.mk0 (z-x) (sub_ne_zero.mpr hne.symm))
    have he : y q = z := by simp [y, q]
    obtain ⟨X, Y, U, ho, ho', hX, hY, _, _, hu⟩ := h x z d hd hxz
    have hv : W q = U := h.overlap (hn q) (hA q) (hB q) ho ho'
      ⟨hx q, hX (mem_ball_self hd)⟩ ⟨hy' q, he.symm ▸ hY (mem_ball_self hd)⟩ (hw q) hu
    rw [hl.apply_eq_of_preconnectedSpace p q, hv]
    exact fun L hL R hR => hu.separate L (a.sector.ambient.generated.mono hX hL)
      R (b.sector.ambient.generated.mono hY hR)
  · rintro Z ho ⟨x, hxZ⟩
    let q : ℂ × ℂˣ := (x, 1)
    obtain ⟨X, Y, U, oX, oY, hX, hY, hx', _, hu⟩ :=
      h.shrink (hn q) ho isOpen_univ hxZ (mem_univ _)
    have hv := h.overlap (hn q) (hA q) (hB q) oX oY ⟨hx q, hX⟩ ⟨hy' q, hY⟩ (hw q) hu
    rw [hl.apply_eq_of_preconnectedSpace p q, hv]
    exact hu.first.mono hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
