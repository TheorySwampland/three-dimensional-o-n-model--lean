module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two applications of the aperture estimate. The same advances
bound the outward charge and the complementary inward charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net


theorem single (q : Lower.Source G τ ℱ) (v : Vacuum X) (hu : U X = X)
    (hs : 0 < s) (hw : w ≤ s) {P Q : VonNeumannAlgebra H}
    (hD : conjugate U (𝓜 (lower c a s)) ≤ P) (hK : Apart P (conjugate U (𝓜 (upper c a s))))
    (hY : ∀ l d, Apart (conjugate U (𝓜 (box c (a+s) l d))) (𝓜 B))
    (hm : P ≤ Q) (he : Q ≤ join P (conjugate U (𝓜 (tip c a s w)))) :
    Advance X P Q (𝓜 B) (fee X 𝓜 c a s w) := by
  have hx : Approximable (conjugate U (𝓜 (tip c a s w))) := by
    obtain ⟨_,h⟩ := q.planar.matrix _ (box_open c (a+s/3) 0 w) (box_bounded _ _ _ _)
    exact ⟨_,h.conjugate U⟩
  refine Corner.Thin.advance v hx hD hK (conjugate_mono U (q.planar.isotone ?_))
    (hY _ _) (hY _ _) hm he ?_
  · exact fun z hz => ⟨hz.1.trans_le (by linarith only [hs]),hz.2.1,hz.2.2.trans_le hw⟩
  rw [conjugate_commutant,chargeAt_fixed U v.unit hu]
  exact le_rfl

theorem sides_disjoint : Disjoint (below 0) (above 0) :=
  disjoint_left.mpr fun z hz hy => lt_asymm (show z.im < 0 from hz) hy

theorem box_disjoint (c a s : ℝ) : Disjoint (lower c a s) (upper c a s) :=
  disjoint_left.mpr fun _ hx hy => lt_asymm hx.2.2 hy.2.1

theorem advance (q : Lower.Source G τ ℱ) (v : Vacuum X) (p : Pair G X u h)
    (d : Scale c a r u h) (ha : IsOpen A) (hb : IsOpen B)
    (hs : A ⊆ box c a 0 h) (hy : Scale.Remote c a r h B) :
    Advance X (𝓜 (below 0)) (join (𝓜 (below 0)) (𝓜 A)) (𝓜 B)
      (fee X 𝓜 c a (10000*r) (16*u*h) + fee X 𝓜 c a (100*r) (16*u*h)) := by
  have hY := fun z hz => d.distant hy (z := z) hz
  have h₁ : Advance X (𝓜 (below 0)) (mid p c a r) (𝓜 B)
      (fee X 𝓜 c a (10000*r) (16*u*h)) := by
    refine single q v p.fix_left (by linarith only [d.margin.1])
      (by linarith only [d.cost,d.margin.1]) ?_ ?_
      (carry_far q p.left_in hb (fun z hz => (hY z hz).1))
      (le_join_left _ _) (mid_le q p d)
    · exact p.left_out (box_open _ _ _ _) below_open (fun _ hz => d.reverse hz.2.2)
    exact (q.planar.locality sides_disjoint).mono le_rfl
      (p.left_out (box_open _ _ _ _) above_open (fun _ hz => d.reverse_upper hz.2.1))
  have h₂ : Advance X (mid p c a r)
      (join (mid p c a r) (conjugate p.right (𝓜 (tip c a (100*r) (16*u*h))))) (𝓜 B)
      (fee X 𝓜 c a (100*r) (16*u*h)) := by
    refine single q v p.fix_right (by linarith only [d.margin.1])
      (by linarith only [d.cost,d.margin.1]) (le_join_right _ _) ?_
      (carry_far q p.right_in hb (fun z hz => (hY z hz).2))
      (le_join_left _ _) le_rfl
    exact ((q.planar.locality sides_disjoint).mono le_rfl
      (p.right_out (box_open _ _ _ _) above_open (fun _ => d.outside))).join_left
      ((q.planar.locality (box_disjoint c a (100*r))).conjugate p.right)
  exact (h₁.trans h₂ v).restrict v (le_join_left _ _)
    (join_le.mpr ⟨h₁.mono.trans h₂.mono,near_le q p d ha hs⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
