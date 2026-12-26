module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Pin
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic

/-! The visible action admits a representation with all penalties off
the plane. The charged comparison therefore holds before conditioning
on any outer coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang PhaseDiagram Moderate.Compare
open Large.Plane (energy Charged charged_exchange place place_first place_other)
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

private theorem exterior (h : Easy hab J g U) :
    ∃ (p A : I → Fin N → ℝ) (z : ℝ), (∀ i, p i a = 0) ∧ (∀ i j, 0 ≤ A i j) ∧
      (∀ i, A i a = 0) ∧ (∀ i, A i b = 0) ∧
      ∀ σ, U σ = linearField b p σ - (∑ i, ∑ j, A i j * (bias i j σ)^2) + z := by
  obtain ⟨q,C,z,hC,hb,hU⟩ := h.allowed
  let p (i : I) (j : Fin N) := if j = a then 0 else q i j
  let A (i : I) (j : Fin N) := if j = a then 0 else C i j
  let ω : I → Circle := fun _ => ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  refine ⟨p,A,z,fun i => by simp [p],fun i j => ite_nonneg le_rfl (hC i j),
    fun i => by simp [A],fun i => by simp [A,hb],fun σ => ?_⟩
  have hz (i : I) : (place hab σ ω i).val a = 0 := by
    rw [place_first]
    simp [ω, XY.re]
  have hp : linearField b q (place hab σ ω) = linearField b p σ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rcases eq_or_ne j a with rfl | ha
    · simp [p,hz]
    · simp only [p, ite_eq_right ha, place_other hab σ ω i j ha (Finset.mem_erase.mp hj).1]
  rw [← h.visible σ ω, hU, hp]
  refine congrArg (· + z) (congrArg (linearField b p σ - ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_))
  rcases eq_or_ne j a with rfl | ha
  · simp [A, bias, hz]
  rcases eq_or_ne j b with rfl | hj
  · simp [A, hb]
  · simp only [A, ite_eq_right ha, bias, place_other hab σ ω i j ha hj]

variable [Fintype E]

theorem charged_field (h : Easy hab J g U) (u v : E → I) :
    ∃ (W : (I → Spin N) → ℝ) (w : I → Fin N → ℝ), Charged b a W ∧
      (∀ i, w i a = g i) ∧ energy a u v J g U = fun σ => W σ + linearField b w σ := by
  obtain ⟨p,A,z,hp,hA,ha,hb,hu⟩ := exterior h
  let w (i : I) (j : Fin N) := p i j + if j = a then g i else 0
  have hc := (charged_pins (charged_exchange u v h.bond hab.symm) hab hA ha hb).shift z
  refine ⟨_,w,hc,fun i => by simp [w, hp],?_⟩
  funext σ
  have hw : linearField b w σ = linearField b p σ + projection g a σ := by
    have hm : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab,Finset.mem_univ _⟩
    simp only [linearField, w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq_of_mem' _ _ _ hm, projection]
  rw [Large.Plane.energy, hw, hu]
  ring

theorem square_sub_le (h : Easy hab J g U) (u v : E → I) (f : I → ℝ) :
    let L := mean (energy a u v J g U)
    L (fun σ => (projection f a σ)^2 - (projection f b σ)^2) ≤ (L (projection f a))^2 := by
  obtain ⟨W,w,hW,hw,he⟩ := charged_field h u v
  rw [he]
  exact hW.square_sub_le hab.symm (fun i => (h.field i).trans_eq (hw i).symm) f

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
