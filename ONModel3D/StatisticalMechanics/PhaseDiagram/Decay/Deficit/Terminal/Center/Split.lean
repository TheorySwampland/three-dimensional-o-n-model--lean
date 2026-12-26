module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Mean

/-! The low kept cumulants are bounded in both Schatten exponents. The signed
zero-field bound is combined with square bounds for the differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u q c z : ℝ} {R r : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J] [Fintype J]
  {X : J → Finset Site} {T : Finset J} {e : J} {D : Finset Site}
  {d : J → Prop} [DecidablePred d]

theorem add_delta {L K : (J → Site) → ℝ} (hq : 2 ≤ q) (hx : ∀ a, X a ⊆ D)
    (hk : Cross q (bend d (clip D X K)) c)
    (hl : rect X (fun x => L x - K x) ≤ z) :
    Cross q (bend d (clip D X L)) (c+z) := by
  let M := clip D X (fun x => L x-K x)
  have hM : Cross q (bend d M) z := by
    intro _
    refine ((isCross hq).bending d M).trans ?_
    unfold M
    rwa [clip_size hx]
  intro _
  let T := fun x => K x + (L x-K x)
  have he : L = T := funext fun x => by unfold T; ring
  rw [he]
  unfold T
  rw [clip_sum]
  exact (isCross hq).add hk hM

theorem two_add (hr : 3 ≤ r) (hm : 1 ≤ M) :
    2*r + (r:ℝ)^M ≤ (r:ℝ)^(M+1) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (r:ℝ) ≤ (r:ℝ)^M := Real.self_le_rpow_of_one_le (by linarith) hm
  rw [Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0)]
  nlinarith

variable (h : Input i j ν s w A M R r p E H F) (h₂ : 2 ≤ Fintype.card J)
    (h₃ : Fintype.card J ≤ 3) (hd : ∃ a, d a) (hd' : ∃ a, ¬d a)

include h h₂ h₃ hd hd'

theorem wide (hx : ∀ a, X a ⊆ ahead (slab s w R) A R r p) :
    Cross (13/4) (bend d (clip (slab s w R) X (Tensor.joint H (signalAt i j ν R))))
      ((r:ℝ)^(M+1)) := by
  obtain ⟨a,ha⟩ := hd
  have h₁ := h.bands J h₃ X hx 0 1 (h.region.range.1.trans h.region.range.2)
    le_rfl a (fun _ hv => all_levels (mem_filter.mp (hx a hv)).1)
  rw [Real.one_rpow,mul_one] at h₁
  have hk : Cross (13/4) (bend d (clip (slab s w R) X (baseJet i j ν R))) r :=
    h.prior.full h.region h.state h₂ h₃ d ⟨a,ha⟩ hd' hx
  intro _
  refine (add_delta (by norm_num) (fun a => (hx a).trans (filter_subset _ _)) hk h₁.2).trans ?_
  have he := two_add ((by norm_num : 3 ≤ 216).trans h.region.large) h.prior.positive
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem narrow (hx : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (a : J) (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) :
    Cross 4 (bend d (clip (slab s w R) X (Tensor.joint H (signalAt i j ν R))))
      ((r:ℝ)^(M+1)*u^(1/8:ℝ)) := by
  have hR : 2 ≤ R := (by norm_num : 2 ≤ 16).trans h.region.radius
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  have h₁ := h.bands J h₃ X hx t u hu hu' a hi
  have hk : Cross 4 (bend d (clip (slab s w R) X (baseJet i j ν R))) (2*r*u^(1/4:ℝ)) :=
    h.prior.thin h.state hR h.region.width hu₀.le h₂ h₃ d hd hd' a hi
  intro _
  refine (add_delta (by norm_num) (fun a => (hx a).trans (filter_subset _ _)) hk h₁.2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (two_add ((by norm_num : 3 ≤ 216).trans h.region.large) h.prior.positive)
    (by positivity : 0 ≤ u^(1/8:ℝ)))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu₀ hu' (by norm_num)) (by positivity)) le_rfl


omit hd hd' in
theorem pure_delta (hx : ∀ a, X a ⊆ core (slab s w R) A R r p) :
    rect X (fun x => Tensor.joint H (signalAt i j ν R) x - baseJet i j ν R x) ≤ r := by
  let W := core (slab s w R) A R r p
  let Q := scaled i j ν R W
  let k := Fintype.card J
  have hk : 1 ≤ k := (by norm_num : 1 ≤ 2).trans h₂
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have he : (fun x : J → ↥W =>
      Tensor.joint H (signalAt i j ν R) (fun a => (x a).val) - baseJet i j ν R (fun a => (x a).val)) =
      Correction.delta (state ν.toMeasure) H Q (fun y => E (Q y)) := by
    funext x
    rw [Correction.delta,ite_eq_right (by omega : Fintype.card J ≠ 1),add_zero]
    rfl
  refine (rect_mono hx _).trans ?_
  rw [rect_size,he,Correction.delta_size (Fintype.equivFin J).symm]
  exact (h.ordinary.bound k hk h₃).trans
    (Real.rpow_le_self_of_one_le h.region.order' (Correction.limit_range k).2)

theorem pure_wide (hx : ∀ a, X a ⊆ core (slab s w R) A R r p) :
    Cross (13/4) (bend d (clip (slab s w R) X (Tensor.joint H (signalAt i j ν R))))
      ((r:ℝ)^2) := by
  have hk : Cross (13/4) (bend d (clip (slab s w R) X (baseJet i j ν R))) r :=
    h.prior.full h.region h.state h₂ h₃ d hd hd' (fun a => (hx a).trans core_forward)
  intro _
  refine (add_delta (by norm_num) (fun a => (hx a).trans core_sub) hk
    (pure_delta h h₂ h₃ hx)).trans ?_
  have hr : (216:ℝ) ≤ r := by exact_mod_cast h.region.large
  nlinarith

theorem pure_narrow (hx : ∀ a, X a ⊆ core (slab s w R) A R r p) :
    Cross 4 (bend d (clip (slab s w R) X (Tensor.joint H (signalAt i j ν R))))
      ((r:ℝ)^(-200:ℝ)) := by
  intro _
  exact Cross.pad (p := 4) (F := Tensor.joint H (signalAt i j ν R))
    (U := core (slab s w R) A R r p) (s := d)
    (by norm_num) (h.low J h₂ h₃ d hd hd') hx


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
