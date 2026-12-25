module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Positive

/-! The splitting of a dyadic torus by two parallel bond planes, plateau/seamfield.md.
One plane is a given coordinate plane, the other is opposite to it on the torus. The two
halves are exchanged by the reflection and joined by the bonds which cross the planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open Filter
open LayerBridge.Capacity (exchange)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped InnerProductSpace NNReal

/-- The two halves of a dyadic torus on the sides of one coordinate plane. The sites of
both are labelled by `I`, the bonds inside each by `E`, and `b` counts the bonds which
join a site to its reflection. -/
structure Halves (L : ℕ) (k : Fin 3) (up : Bool) (m : ℤ) (I E : Type)
    [Fintype I] [Fintype E] where
  /-- The ends of the bonds. -/
  (u v : E → I)
  /-- The number of crossing bonds. -/
  b : I → ℝ≥0
  /-- The sites of the two halves. -/
  (lower upper : I → DyadicTorus L)
  bijective : Function.Bijective (Sum.elim lower upper)
  energy : ∀ {N : ℕ+} (η : DyadicTorus L → Spin N), torusEnergy (dyadicProjection L) η =
    exchange u v (fun _ => 1) (η ∘ lower) + exchange u v (fun _ => 1) (η ∘ upper) +
      ∑ x, (b x : ℝ) * ⟪(η (lower x)).val, (η (upper x)).val⟫_ℝ
  connected : ∀ x y, Relation.ReflTransGen (Bonded u v) x y
  mirror : ∀ (x : I) (y : Site), dyadicProjection L y = lower x →
    dyadicProjection L ((Normal.axis k).mirror (height up m) y) = upper x
  cover : ∀ y ∈ side k up m, |2 * y k - height up m| < 2 ^ (L + 2) →
    ∃ x, lower x = dyadicProjection L y

/-- On large tori a given box on the side of the plane lies in the lower half. -/
theorem eventually_cover (k : Fin 3) (up : Bool) (m : ℤ) (r : ℕ) :
    ∀ᶠ L in atTop, ∀ (I E : Type) [Fintype I] [Fintype E] (H : Halves L k up m I E),
      ∀ y ∈ side k up m ∩ box r, ∃ x, H.lower x = dyadicProjection L y := by
  filter_upwards [eventually_ge_atTop (2 * r + (height up m).natAbs)] with L hL I E _ _ H y hy
  refine H.cover y hy.1 ?_
  have hr := hy.2
  simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] at hr
  have hr := hr k
  have hp : (L : ℤ) < 2 ^ (L + 2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [abs_lt]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
