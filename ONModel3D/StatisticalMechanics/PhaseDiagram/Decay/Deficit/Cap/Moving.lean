module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Hold

/-! From simultaneous low increments to the estimates on every interior report,
with the marked width retained after restoring the current center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report


theorem Shift.mono {W V Ω : Type} [Fintype V] [DecidableEq V] {Q : V → Ω → ℝ}
    {r : ℕ} {M : Fin r → V → Prop} {e : Fin r} {u v : ℝ} {E E' : W → (Ω → ℝ) → ℝ}
    (h : Shift Q M e u E E') (hu : u ≤ v) : Shift Q M e v E E' := by
  intro B hB h₃
  refine (h B hB h₃).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold factor
  split_ifs
  · exact hu
  exact le_rfl

namespace Trial.Slice

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} {T : Trial N S K r} {a δ d c m : ℝ}
    (s : T.Slice a δ) {ξ : Record K}

theorem span_shift (h : s.ready ξ) (e : Fin r) (z : Index T.R)
    (ha : 1 ≤ a) (hd : 0 < d) (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3) (hu : s.Uniform d ξ) :
    Shift T.Q (T.position e (T.region z)) e (Index.width z ^ (1/500:ℝ))
      (fun _ : ↥(s.span ξ) => T.E (s.lo ξ) ξ) (fun t => T.E t ξ) := by
  have hz := Index.pos z
  have h₁ := T.shift (k := fun t : ↥(s.span ξ) => t.val) (s.valid h (s.lo_mem ξ)).1
    (fun t => (s.valid h t.2).1) ha (Real.rpow_nonneg hz.le (1/200)) hd.le hs
    (s.first_size h e z) (fun B hB => hu e B hB z h)
  exact h₁.symm.mono (Real.rpow_le_rpow_of_exponent_ge hz (Index.le z) (by norm_num))

/-- Moving-center conclusion for all interior reports of the piece. -/
def Interior (m : ℝ) (ξ : Record K) : Prop :=
  s.ready ξ → ∀ (e : Fin r) (z : Index T.R),
    T.Moving ξ (s.inside ξ) e (T.region z) (2^r * fixedSize r m * Index.width z ^ (1/500:ℝ))

theorem interior (ha : 1 ≤ a) (hd : 0 < d) (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3)
    (hm : 0 < m) (hu : s.Uniform d ξ) (hf : s.All m ξ) : s.Interior m ξ := by
  intro h e z
  have h₁ := s.span_shift h e z ha hd hs hu
  have h₂ := Index.pos z
  let t (i : ↥(s.inside ξ)) : ↥(s.span ξ) :=
    ⟨i,mem_Icc.mpr ⟨(mem_Ico.mp i.2).1,(mem_Ico.mp i.2).2.le⟩⟩
  let t' (i : ↥(s.inside ξ)) : ↥(s.span ξ) :=
    ⟨i.val+1,mem_Icc.mpr ⟨(mem_Ico.mp i.2).1.trans i.val.le_succ,(mem_Ico.mp i.2).2⟩⟩
  exact T.moving (fixedSize_pos e hm).le (by positivity) (hf h e z) (h₁.comp t) (h₁.comp t')

theorem interior_chance {c' y : ℝ} (hr : 1 ≤ r)
    (hc : Maximal c) (hc' : Projection c') (hc₀ : 0 ≤ c') (ha : 1 ≤ a) (hd : 0 < d)
    (hδ : 0 < δ) (hm : 0 < m) (hy : 0 ≤ y)
    (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3) (hstep : 2*δ*a ≤ d^2)
    (hm' : c' ≤ m) (he : c*(2*δ*a) ≤ d^2*y) :
    Usually T.tree (s.Interior m)
      (r * (4*(r:ℝ)^3 * (y^2000 * 128)) + r * (2^r * (m⁻¹^2000 * 128))) := by
  have h₁ := s.vary hr (zero_le_one.trans ha) hδ.le hd hy hc he
  have h₂ := s.hold ha hd hstep hs hc' hc₀ hm hm'
  exact (h₁.and h₂).imp fun _ h => s.interior ha hd hs hm h.1 h.2

end Trial.Slice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
