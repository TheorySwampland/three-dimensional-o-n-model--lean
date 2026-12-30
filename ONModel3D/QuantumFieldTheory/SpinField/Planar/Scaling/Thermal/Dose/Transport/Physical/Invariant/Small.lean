module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Exchange
public import UniqueCFT.Conformal.Domain.Trace
public import UniqueCFT.Entropy.WordAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An algebra preserved by real translations and their opposites has a
vacuum orbit generated inside the unit disk. Analytic continuation handles
short translations and the exchange of the two flows gives dilations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (StandardAt)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Complex Filter
open scoped Topology InnerProductSpace Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open UniqueCFT.Geometry.Wedge (Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (meet)
open UniqueCFT.Diamond.Domain (UpperTrace)
open Set

section Group

variable {G : Type*} [Group G] {l u k m s : Flow G}

theorem generate (h : Triangle l u k m s) (S : Submonoid G) (hu : ∀ t, u t ∈ S)
    (hk : ∀ t, k t ∈ S) (t : ℝ) : l t ∈ S := by
  let w := Real.exp (t/2) - 1
  have hz : 1 + 1*w = Real.exp (t/2) := by unfold w; ring
  have he := h.exchange (v := 1) (w := w) (by rw [hz]; exact Real.exp_pos _)
  rw [hz,Real.log_exp,two_mul,add_halves] at he
  have ht := mul_mem (hk (-(w / Real.exp (t/2)))) (mul_mem (hu 1) (hk w))
  rw [he,← mul_assoc,← mul_assoc,← k.add,neg_add_cancel,k.zero,one_mul] at ht
  have ht' := mul_mem (hu (-(Real.exp (t/2) * 1))) ht
  rwa [← mul_assoc,← u.add,neg_add_cancel,u.zero,one_mul] at ht'

end Group

/-- Vectors prepared inside the unit disk by operators in the given algebra. -/
@[expose] def cells (M : ℝ → VonNeumannAlgebra E) (A : VonNeumannAlgebra E) (Ω : E) : Set E :=
  {x | ∃ r ∈ Ioo (0:ℝ) 1, ∃ X ∈ M r, X ∈ A ∧ X Ω = x}

@[expose] noncomputable def small (M : ℝ → VonNeumannAlgebra E) (A : VonNeumannAlgebra E) (Ω : E) :=
  (Submodule.span ℂ (cells M A Ω)).topologicalClosure

@[expose] def stable (L : Submodule ℂ E) : Submonoid (Motion E) where
  carrier := {g | ∀ x ∈ L, g x ∈ L}
  one_mem' := fun _ hx => hx
  mul_mem' := fun hu hv _ hx => hu _ (hv _ hx)

variable {M : ℝ → VonNeumannAlgebra E} {A : VonNeumannAlgebra E} {Ω : E}

theorem of_cells {T : E →L[ℂ] E} (h : ∀ x ∈ cells M A Ω, T x ∈ small M A Ω) :
    ∀ x ∈ small M A Ω, T x ∈ small M A Ω := by
  have hs : Submodule.span ℂ (cells M A Ω) ≤ (small M A Ω).comap T.toLinearMap :=
    Submodule.span_le.mpr h
  exact fun _ hx => closure_minimal (t := T ⁻¹' (small M A Ω : Set E))
    (s := (Submodule.span ℂ (cells M A Ω) : Set E)) hs (isClosed_closure.preimage T.continuous) hx

theorem move_axis (w : ℝ → Motion E) (hf : ∀ t, w t Ω = Ω)
    (ha : ∀ t, ∀ X ∈ A, (w t).conjStarAlgEquiv X ∈ A)
    (htr : ∀ x, UpperTrace (fun t => w t x))
    (hm : ∀ r s, 0 < r → r < s → ∃ δ > (0:ℝ), ∀ t, |t| < δ →
      ∀ X ∈ M r, (w t).conjStarAlgEquiv X ∈ M s)
    (t : ℝ) : w t ∈ stable (small M A Ω) := by
  refine of_cells (T := (w t).toLinearIsometry.toContinuousLinearMap) ?_
  rintro _ ⟨r,hr,X,hx,hy,rfl⟩
  obtain ⟨s,hs,hs'⟩ := exists_between hr.2
  obtain ⟨δ,hδ,ht⟩ := hm r s hr.1 hs
  refine (htr (X Ω)).mem_closure _ (neg_lt_self hδ) ?_ t
  intro b hb
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨s,⟨hr.1.trans hs,hs'⟩,_,ht b (abs_lt.mpr hb) X hx,ha b X hy,?_⟩)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,(w b).symm_apply_eq.mpr (hf b).symm]

theorem expand {l : Flow (Motion E)} (hl : ∀ t, l t ∈ stable (small M A Ω))
    (hf : ∀ t, l t Ω = Ω) (ha : ∀ t, ∀ X ∈ A, (l t).conjStarAlgEquiv X ∈ A)
    (hm : ∀ t r, 0 < r → ∀ X ∈ M r, (l t).conjStarAlgEquiv X ∈ M (Real.exp t * r))
    {r : ℝ} (hr : 0 < r) {X : E →L[ℂ] E} (hx : X ∈ M r) (hy : X ∈ A) : X Ω ∈ small M A Ω := by
  let t := Real.log (2*r)
  have hs : Real.exp (-t) * r ∈ Ioo (0:ℝ) 1 := by
    rw [Real.exp_neg,show Real.exp t = 2*r from Real.exp_log (by positivity)]
    exact ⟨by positivity,(inv_mul_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have ht : l (-t) (X Ω) ∈ small M A Ω := by
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨_,hs,_,hm _ _ hr X hx,ha _ X hy,?_⟩)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,(l _).symm_apply_eq.mpr (hf _).symm]
  have h₁ := hl t _ ht
  change (l t * l (-t)) (X Ω) ∈ _ at h₁
  rwa [← l.add,add_neg_cancel,l.zero] at h₁

theorem small_le (hm : ∀ r s, 0 < r → r ≤ s → M r ≤ M s) :
    small M A Ω ≤ (orbit (meet (M 1) A) Ω).topologicalClosure := by
  apply Submodule.topologicalClosure_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r,hr,X,hx,hy,rfl⟩
  exact ⟨X,⟨hm _ _ hr.1 hr.2.le hx,hy⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
