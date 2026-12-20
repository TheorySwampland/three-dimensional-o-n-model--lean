module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Envelope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Penalty

/-! The compact constrained envelope in continuity/sphere.md (1).
The quadratic penalties give concavity in the squared field in the
limit. Each maximizing affine function then has the common slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Set Filter

variable {Ω : Type*}

def constrained (X Y F : Ω → ℝ) (b x : ℝ) : ℝ :=
  sSup ((fun ω => x * X ω + F ω) '' {ω | Y ω = b})

variable [TopologicalSpace Ω] [CompactSpace Ω] {X Y F : Ω → ℝ} {b : ℝ}
  (hX : Continuous X) (hY : Continuous Y) (hF : Continuous F)

include hX hY hF

theorem exists_constrained_eq (hb : ∃ ω, Y ω = b) (x : ℝ) :
    ∃ ω, Y ω = b ∧ x * X ω + F ω = constrained X Y F b x := by
  have hc : IsCompact {ω | Y ω = b} := (isClosed_eq hY continuous_const).isCompact
  have hn : {ω | Y ω = b}.Nonempty := hb
  exact (hc.image ((hX.const_mul x).add hF)).sSup_mem (hn.image _)

theorem le_constrained {ω : Ω} (hω : Y ω = b) (x : ℝ) :
    x * X ω + F ω ≤ constrained X Y F b x := by
  have hc : IsCompact {ω | Y ω = b} := (isClosed_eq hY continuous_const).isCompact
  exact le_csSup (hc.image ((hX.const_mul x).add hF)).bddAbove ⟨ω,hω,rfl⟩

theorem convexOn_constrained (hb : ∃ ω, Y ω = b) :
    ConvexOn ℝ (Ioi 0) (constrained X Y F b) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x _ y _ a d ha hd had
  simp only [smul_eq_mul]
  obtain ⟨ω,hω,he⟩ := exists_constrained_eq hX hY hF hb (a*x+d*y)
  rw [← he]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (le_constrained hX hY hF hω x) ha)
    (mul_le_mul_of_nonneg_left (le_constrained hX hY hF hω y) hd))
  linarith only [congrArg (fun t => t * F ω) had]

theorem concaveOn_constrained_sqrt (hb : ∃ ω, Y ω = b)
    (hp : ∀ᶠ C : ℝ in atTop, ConcaveOn ℝ (Ioi 0)
      (fun t => sSup (range fun ω => Real.sqrt t * X ω + F ω - C * (Y ω - b)^2))) :
    ConcaveOn ℝ (Ioi 0) (fun t => constrained X Y F b (Real.sqrt t)) := by
  refine concaveOn_of_tendsto hp fun t _ => ?_
  exact tendsto_penalty ((hX.const_mul (Real.sqrt t)).add hF) hY hb

theorem eq_deriv_constrained
    (hs : ConcaveOn ℝ (Ioi 0) (fun t => constrained X Y F b (Real.sqrt t)))
    {x : ℝ} (hx : 0 < x) {ω : Ω} (hω : Y ω = b)
    (he : x * X ω + F ω = constrained X Y F b x) :
    X ω = deriv (constrained X Y F b) x :=
  (deriv_envelope_eq (convexOn_constrained hX hY hF ⟨ω,hω⟩) hs hx
    (fun t _ => le_constrained hX hY hF hω t) he).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
