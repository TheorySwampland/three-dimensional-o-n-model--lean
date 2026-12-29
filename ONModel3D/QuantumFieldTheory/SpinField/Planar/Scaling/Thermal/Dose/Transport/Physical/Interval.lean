module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Reverse
import UniqueCFT.Analysis.Modular.Generation.Pair

/-! The future cone of zero, the past cone of one and the double cone
between them. Their modular groups generate the exchange of the time
translation with its conjugate under the modular conjugation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Diamond.Domain (TubeAxis)
open Real (exp log)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Conjugation of a unitary by an antiunitary involution. -/
def turn (J : Conjugation E) : Motion E →* Motion E where
  toFun g := (J.act.trans g).trans J.act
  map_one' := LinearIsometryEquiv.ext J.twice
  map_mul' a b := LinearIsometryEquiv.ext fun x => by
    change J.act (a (b (J.act x))) = J.act (a (J.act (J.act (b (J.act x)))))
    rw [J.twice]

theorem turn_apply (J : Conjugation E) (g : Motion E) (x : E) :
    turn J g x = J.act (g (J.act x)) := rfl

variable [CompleteSpace E] {F P D : VonNeumannAlgebra E} {Ω : E} {l u : Flow (Motion E)}

/-- The covariant cones on the time axis. The dilation about the tip is
the modular group of each cone. -/
structure Cones (Ω : E) (F P D : VonNeumannAlgebra E) (l u : Flow (Motion E)) : Prop where
  future : StandardAt F Ω
  past : StandardAt P Ω
  middle : StandardAt D Ω
  scale : ∀ t v, l t * u v = u (exp t * v) * l t
  forward : ∀ t, unitary (standard future.1 future.2) t = l t
  backward : ∀ t, unitary (standard past.1 past.2) t = u 1 * l (-t) * u (-1)
  below : D ≤ F
  above : D ≤ P
  shrink : ∀ t, 0 ≤ t → conjugate (l (-t)) D ≤ D
  retract : ∀ t, 0 ≤ t → conjugate (u 1 * l (-t) * u (-1)) D ≤ D

theorem Cones.triangle (h : Cones Ω F P D l u) :
    ∃ k s : Flow (Motion E), Triangle l u k (modularFlow (standard h.middle.1 h.middle.2)) s ∧
      Triangle.Reverses k (modularFlow (standard h.middle.1 h.middle.2)) s (turn (mirror h.middle)) ∧
      ∃ A : TubeAxis E, ∀ (t : ℝ) x, A.act t x = k (-t) x := by
  obtain ⟨k, hk⟩ := Physical.backward h.future h.middle h.below fun t ht => by
    rw [h.forward]
    exact h.shrink t ht
  have hi := localSpace_mono h.above Ω
  have hs : HalfSided (standard h.past.1 h.past.2) (standard h.middle.1 h.middle.2) :=
    h.past.halfSided h.middle fun t ht => by
      rw [boostAt_eq h.past, Real.log_exp, h.backward]
      exact h.retract t ht
  refine ⟨k, shift hi hs, ⟨h.scale, fun t w => ?_, fun t => ?_, fun t => ?_, fun t a => ?_⟩,
    ⟨fun t => ?_, fun a => ?_, fun a => ?_⟩, hk.axis⟩
  · rw [← h.forward]
    exact hk.scale t w
  · have he := hk.ratio t
    rw [h.forward, l.neg, mul_inv_eq_iff_eq_mul] at he
    exact he
  · have he := shift_ratio hi hs t
    rw [h.backward, unitary_neg, inv_mul_eq_iff_eq_mul] at he
    exact he
  · have he := shift_scale_right hi hs (Real.exp_pos t) a
    rw [Real.log_exp] at he
    exact he
  · apply LinearIsometryEquiv.ext
    intro x
    change polar _ (motion _ t (polar _ x)) = motion _ t x
    rw [polar_motion, polar_twice]
  · apply LinearIsometryEquiv.ext
    intro x
    rw [turn_apply, hk.inner, (mirror h.middle).twice]
  · apply LinearIsometryEquiv.ext
    intro x
    have he := shift_reflect hi hs a (polar (standard h.middle.1 h.middle.2) x)
    rw [polar_twice] at he
    exact he

/-- Unitary transport of the polar conjugation. -/
theorem mirror_transport {M N : VonNeumannAlgebra E} (h : StandardAt M Ω) (k : StandardAt N Ω)
    {c : Motion E} (hc : c Ω = Ω) (he : conjugate c M = N) (x : E) :
    (mirror k).act (c x) = c ((mirror h).act x) := by
  subst he
  have hs (y : E) : y ∈ localSpace M Ω ↔ c y ∈ localSpace (conjugate c M) Ω := by
    rw [← hc]
    simpa only [hc] using localSpace_covariant c M Ω y
  have hi (y : E) : y ∈ (localSpace M Ω).mulI ↔ c y ∈ (localSpace (conjugate c M) Ω).mulI := by
    constructor <;> intro hy <;> obtain ⟨z, hz, hw⟩ := mem_mulI_iff.mp hy
    · exact mem_mulI_iff.mpr ⟨c z, (hs z).mp hz, by rw [hw, map_smul]⟩
    · refine mem_mulI_iff.mpr ⟨c.symm z, (hs _).mpr (by rwa [c.apply_symm_apply]), c.injective ?_⟩
      rw [hw, map_smul, c.apply_symm_apply]
  have hg (y z : E) : UniqueCFT.Modular.Graph (standard h.1 h.2) y z ↔
      UniqueCFT.Modular.Graph (standard k.1 k.2) (c y) (c z) := by
    unfold UniqueCFT.Modular.Graph
    rw [← map_add, ← map_sub]
    exact and_congr (hs _) (hi _)
  refine polar_of_graph_pair (standard h.1 h.2) (standard k.1 k.2)
    c.toContinuousLinearEquiv.toContinuousLinearMap c.toContinuousLinearEquiv.toContinuousLinearMap
    (fun y z => (hg y z).mp) (fun y z hy => (hg _ _).mpr ?_) x
  have ha (w : E) : c (c.toContinuousLinearEquiv.toContinuousLinearMap.adjoint w) = w := by
    have hu : c.toContinuousLinearEquiv.toContinuousLinearMap.adjoint w = c.symm w :=
      ext_inner_right ℂ fun v => by
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact (c.symm.inner_map_map w (c v)).symm.trans (by rw [c.symm_apply_apply])
    rw [hu, c.apply_symm_apply]
  rwa [ha, ha]

/-- In the coordinate of the double cone between minus one and one. -/
structure Exchanges (Ω : E) (J : Conjugation E) (l u : Flow (Motion E)) : Prop where
  scale : ∀ t v, l t * u v = u (exp t * v) * l t
  flip : ∀ t, turn J (l t) = l (-t)
  exchange : ∀ v w, 0 < 1 + v * w →
    u v * turn J (u w) = l (log (1 + v * w)) * turn J (u w) * u v * l (log (1 + v * w))
  axis : ∃ A : TubeAxis E, ∀ (t : ℝ) x, A.act t x = turn J (u (-t)) x

theorem Cones.exchanges (h : Cones Ω F P D l u) (hl : ∀ t, l t Ω = Ω) (hu : ∀ t, u t Ω = Ω)
    {U : VonNeumannAlgebra E} (k : StandardAt U Ω)
    (he : conjugate (u (-1) * l (log 2)) D = U) : Exchanges Ω (mirror k) l u := by
  obtain ⟨q, s, ht, hr, A, hA⟩ := h.triangle
  have hc : (u (-1) * l (log 2)) Ω = Ω := (congrArg (u (-1)) (hl _)).trans (hu _)
  have hm := mirror_transport h.middle k hc he
  have hj (g : Motion E) : turn (mirror k) g = u (-1) * l (log 2) *
      turn (mirror h.middle) ((u (-1) * l (log 2))⁻¹ * g * (u (-1) * l (log 2))) *
        (u (-1) * l (log 2))⁻¹ := by
    generalize u (-1) * l (log 2) = c at hm
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := c.surjective x
    change (mirror k).act (g ((mirror k).act (c y))) =
      c ((mirror h.middle).act (c.symm (g (c ((mirror h.middle).act (c.symm (c y)))))))
    rw [c.symm_apply_apply, ← hm, ← hm, c.apply_symm_apply]
  have hk (v : ℝ) : turn (mirror k) (u v) = q v := (hj _).trans (ht.symmetric_translation hr v)
  exact ⟨h.scale, fun t => (hj _).trans (ht.symmetric_dilation hr t), fun v w hz => by
    rw [hk]
    exact ht.balanced hz, A, fun t x => by rw [hk, hA]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
