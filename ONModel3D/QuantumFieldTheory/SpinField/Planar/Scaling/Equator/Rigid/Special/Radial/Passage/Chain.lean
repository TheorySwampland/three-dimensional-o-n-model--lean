module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Grow
import Mathlib.Tactic.Linarith

/-! The current is determined on products of single insertions separated
by heat intervals. At each insertion only a weak commutator identity is
needed, and at each interval the Taylor estimate transfers its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H J α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H} {Ω : H}
    {M : Set H} {X : α → H → H}

/-- A word on the vacuum, with strict time gaps reading from right to left. -/
inductive Chain (heat : ℝ → H →L[ℂ] H) (X : α → H → H) (Ω : H) : H → Prop
  | nil : Chain heat X Ω Ω
  | cons (k : α) {v : H} {b : ℝ} (hb : 0 < b) (h : Chain heat X Ω v) :
      Chain heat X Ω (X k (heat b v))

/-- The commutator of the large window against one letter, tested between
two vectors with a positive heat interval on either side. -/
def Responds (Φ : Heated U heat J) (hc : Clock U heat) (A : ℕ → ℕ → J)
    (M : Set H) (X : H → H) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ a (ha : 0 < a), ∀ b (hb : 0 < b), ∀ j : ℕ,
    Tendsto (fun n =>
      ⟪Φ.field hc (A n j) ⟨heat a u,hc.regular _ ha _⟩,X (heat b v)⟫_ℂ -
      ⟪X (heat a u),Φ.field hc (A n j) ⟨heat b v,hc.regular _ hb _⟩⟫_ℂ) atTop
      (𝓝 (if j = 0 then ⟪energy U (heat a u),X (heat b v)⟫_ℂ -
        ⟪X (heat a u),energy U (heat b v)⟫_ℂ else 0))

variable (Φ : Heated U heat J) (hc : Clock U heat) (hU : Group U)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hr : ∀ h a, 0 < a → ∀ v w, ⟪v,Φ.op h a a w⟫_ℂ = ⟪Φ.op h a a v,w⟫_ℂ)

include hc hU hsym in
omit [CompleteSpace H] in
theorem heat_energy {a : ℝ} (ha : 0 < a) (v w : H) :
    ⟪energy U (heat a v),w⟫_ℂ = ⟪v,energy U (heat a w)⟫_ℂ := by
  have he (x : H) : energy U (heat a x) = heat (a/2) (energy U (heat (a/2) x)) := by
    rw [← hc.commute _ (half_pos ha) _ (hc.regular _ (half_pos ha) x)]
    have hh := DFunLike.congr_fun (hc.add _ _ (half_pos ha).le (half_pos ha).le) x
    rw [add_halves] at hh
    exact congrArg (energy U) hh
  rw [he v,he w,hsym _ (half_pos ha),← hsym _ (half_pos ha) v]
  exact (energy_symmetric hU.zero (hc.regular _ (half_pos ha) v) (hc.regular _ (half_pos ha) w)).symm

include hU hsym hr in
theorem chain_limit {A : ℕ → ℕ → J} (hA : Series Φ atTop A)
    (hΩ : ∀ t, U t Ω = Ω) (hheat : ∀ a, 0 < a → heat a Ω = Ω)
    (hbase : ∀ j, Tendsto (fun n => Φ.field hc (A n j) ⟨Ω,fixed_orbit hΩ⟩) atTop (𝓝 0))
    (hm : Ω ∈ M) (hx : ∀ k, ∀ v ∈ M, ∀ a > 0, X k (heat a v) ∈ M)
    (hward : ∀ k, Responds Φ hc A M (X k)) {v : H} (hv : Chain heat X Ω v) :
    v ∈ M ∧ ∀ u ∈ M, ∀ a (ha : 0 < a), ∀ j,
      Tendsto (fun n => ⟪u,Φ.field hc (A n j) ⟨heat a v,hc.regular _ ha _⟩⟫_ℂ) atTop
        (𝓝 (if j = 0 then ⟪u,energy U (heat a v)⟫_ℂ else 0)) := by
  induction hv with
  | nil =>
    refine ⟨hm,fun u _ a ha j => ?_⟩
    have h₀ : energy U Ω = 0 := by simp only [energy,hΩ,deriv_const',smul_zero]
    have he : (⟨heat a Ω,hc.regular _ ha _⟩ : orbit U) = ⟨Ω,fixed_orbit hΩ⟩ := Subtype.ext (hheat a ha)
    rw [he,hheat a ha,h₀,inner_zero_right,ite_self]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (hbase j)
  | @cons k v b hb _ ih =>
    refine ⟨hx k _ ih.1 _ hb,fun u hu a ha => across Φ hc hU hsym hr hA u _ ha fun j => ?_⟩
    have h₁ := (hward k u hu v ih.1 a ha b hb j).add (ih.2 _ (hx k u hu a ha) b hb j)
    rw [heat_energy hc hU hsym ha] at h₁
    by_cases h : j = 0
    · simpa only [ite_eq_left h,sub_add_cancel] using h₁
    · simpa only [ite_eq_right h,sub_add_cancel,add_zero] using h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
