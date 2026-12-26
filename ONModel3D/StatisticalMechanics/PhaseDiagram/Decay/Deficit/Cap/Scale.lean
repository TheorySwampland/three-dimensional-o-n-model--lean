module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Success

/-! Collecting the exceptional events for a single order. The schedule, center
variation and projections all use the same segment and the same kept event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Report


namespace Trial

/-- Union cost for a retained slot and a low block. -/
def lowError (r : ℕ) (y : ℝ) := r * (4*(r:ℝ)^3 * (y^2000 * 128))

/-- Union cost for all the subblocks of the top order. -/
def highError (r : ℕ) (m : ℝ) := r * (2^r * (m⁻¹^2000 * 128))

/-- The scales in (3)–(6), at order `r`. Here `b` bounds the low input, `c` and `c'`
are the constants in the two matrix estimates, and `err` is the allowed probability. -/
structure Scale (r : ℕ) (b c c' err : ℝ) where
  a : ℝ
  δ : ℝ
  d : ℝ
  m : ℝ
  n : ℕ
  y : ℝ
  z : ℝ
  ε : ℝ
  order : 1 ≤ r
  ordinary : 1 ≤ a
  variation : 0 < δ
  small : δ ≤ 1
  change : 0 < d
  large : 1 ≤ m
  y_pos : 0 ≤ y
  z_pos : 0 ≤ z
  low : 8*b ≤ a*y
  increment : 2*δ*a ≤ d^2
  project : c' ≤ m
  shift : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3
  maximal : c*(2*δ*a) ≤ d^2*z
  count : 1 + r * (4 * (r:ℝ)^3 * b^2) ≤ δ^2/4 * (n*ε)
  chance : lowError r y + ε + n * (lowError r z + highError r m) ≤ err
  size : ∀ v : ℝ, (r:ℝ)^(-0.03:ℝ) ≤ v → 8 * normalize r v * (n*2*pieceSize r m) ≤ target r

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
  {v b c c' err : ℝ}

/-- The cap at a single order. Its high-order premise is a pathwise event. -/
theorem one (hb : 0 ≤ b) (hc : Maximal c) (hc' : Projection c') (hc₀ : 0 ≤ c')
    (h : T.Moment b) (sc : Scale r b c c' err) (hv : (r:ℝ)^(-0.03:ℝ) ≤ v) :
    Usually T.tree (fun ξ => (∀ k, T.start ≤ k → k ≤ T.stop → T.BoundAt k ξ) →
      T.Success ξ v) err := by
  have h₁ := T.ordinary sc.order (zero_lt_one.trans_le sc.ordinary) sc.y_pos sc.low h
  obtain ⟨f,h₂⟩ := T.split sc.a sc.variation sc.small sc.n ((T.totalCost_le sc.order hb h).trans sc.count)
  have h₃ := Usually.each fun i => (f i).interior_chance sc.order hc hc' hc₀ sc.ordinary
    sc.change sc.variation (zero_lt_one.trans_le sc.large) sc.z_pos sc.shift sc.increment
    sc.project sc.maximal
  rw [Fintype.card_fin] at h₃
  refine (((h₁.and h₂).and h₃).mono sc.chance).imp ?_
  rintro ξ ⟨⟨ho,hf⟩,hi⟩ hξ
  have hp := pieceSize_nonneg sc.order sc.large
  exact T.success (by positivity) ((Real.rpow_nonneg r.cast_nonneg _).trans hv)
    (combine f sc.order sc.large (T.admissible hξ ho) hf hi) (sc.size v hv)

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
