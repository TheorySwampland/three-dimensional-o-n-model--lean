module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Spin

/-! A continuous one-parameter group acting on the base, the mesh and the one-time readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

theorem swing_zero (σ : V → Spin N) : swing G 0 σ = σ := by
  rw [swing, LayerBridge.Capacity.turn_zero, LayerBridge.Capacity.turn_zero]

theorem swing_add (θ φ : ℝ) (σ : V → Spin N) :
    swing G (θ + φ) σ = swing G θ (swing G φ σ) := by
  funext i
  apply Subtype.ext
  ext k
  by_cases ha : k = G.a
  · rw [ha, swing_a, swing_a, swing_a, swing_c, cos_add, sin_add]
    ring
  by_cases hb : k = G.b
  · rw [hb, swing_b, swing_b, swing_b, swing_d, cos_add, sin_add]
    ring
  by_cases hc : k = G.c
  · rw [hc, swing_c, swing_c, swing_a, swing_c, cos_add, sin_add]
    ring
  by_cases hd : k = G.d
  · rw [hd, swing_d, swing_d, swing_b, swing_d, cos_add, sin_add]
    ring
  simp only [swing_other G _ _ i ha hb hc hd]

theorem centers_zero (C : Center E → ℂ) : centers 0 C = C := by
  funext ⟨e,p⟩
  cases p <;> simp [centers]

theorem centers_add (θ φ : ℝ) (C : Center E → ℂ) :
    centers (θ + φ) C = centers θ (centers φ C) := by
  funext ⟨e,p⟩
  cases p <;>
    simp only [centers, cos_add, sin_add, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

theorem turn_zero (q : Base N V E) : turn G 0 q = q :=
  Prod.ext (swing_zero G q.1) (centers_zero q.2)

theorem turn_add (θ φ : ℝ) (q : Base N V E) :
    turn G (θ + φ) q = turn G θ (turn G φ q) :=
  Prod.ext (swing_add G θ φ q.1) (centers_add θ φ q.2)

theorem world_zero (ω : World N V E m) : world G 0 ω = ω := Prod.ext (turn_zero G ω.1) rfl

theorem world_add (θ φ : ℝ) (ω : World N V E m) :
    world G (θ + φ) ω = world G θ (world G φ ω) :=
  Prod.ext (turn_add G θ φ ω.1) rfl

theorem snapshot_zero (x : Snapshot N V E) : snapshot G 0 x = x :=
  Prod.ext (turn_zero G x.1) rfl

theorem snapshot_add (θ φ : ℝ) (x : Snapshot N V E) :
    snapshot G (θ + φ) x = snapshot G θ (snapshot G φ x) :=
  Prod.ext (turn_add G θ φ x.1) rfl

theorem continuous_centers : Continuous (Function.uncurry (centers (E := E))) := by
  refine continuous_pi ?_
  rintro ⟨e,p⟩
  cases p <;> simp only [Function.uncurry, centers, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem continuous_turn : Continuous (Function.uncurry (turn G)) := by
  unfold Function.uncurry turn
  apply Continuous.prodMk
  · exact (continuous_swing G).comp (continuous_fst.prodMk continuous_snd.fst)
  · have h : Continuous (fun p : ℝ × Base N V E => (p.1,p.2.2)) := by fun_prop
    simpa only [Function.comp_def, Function.uncurry] using (continuous_centers (E := E)).comp h

theorem continuous_world : Continuous (Function.uncurry (world (m := m) G)) := by
  unfold Function.uncurry world
  apply Continuous.prodMk _ continuous_snd.snd
  exact (continuous_turn G).comp (continuous_fst.prodMk continuous_snd.fst)

theorem continuous_snapshot : Continuous (Function.uncurry (snapshot G)) := by
  unfold Function.uncurry snapshot
  apply Continuous.prodMk _ continuous_snd.snd
  exact (continuous_turn G).comp (continuous_fst.prodMk continuous_snd.fst)

theorem A_end_true (q : Base N V E) (i : V) :
    G.A (turn G (π/2) q).1 i true = -G.A q.1 i false := by
  simp [A_true]

theorem A_end_false (q : Base N V E) (i : V) :
    G.A (turn G (π/2) q).1 i false = G.A q.1 i true := by
  simp [A_false]

theorem C_end_true (q : Base N V E) (e : E) :
    (turn G (π/2) q).2 (e,true) = -q.2 (e,false) := by
  simp [C_true]

theorem C_end_false (q : Base N V E) (e : E) :
    (turn G (π/2) q).2 (e,false) = q.2 (e,true) := by
  simp [C_false]

theorem amp_end (q : Base N V E) (p : Bool) (i : Side E) :
    G.amp (turn G (π/2) q) p i = G.amp q (!p) i := by
  cases p <;> simp [Stream.Graph.amp, Stream.Graph.drift, A_end_true, A_end_false, C_end_true,
    C_end_false]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
