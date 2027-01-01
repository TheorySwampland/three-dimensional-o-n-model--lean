module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Endpoint

/-! Compare the retained part to one fixed sweep. Missing
portions of the old condition may be dropped first by interval
monotonicity and then restored through the two local endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep

open Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (frameCharge)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {A B D E F N P Q S T X Y : Set ℂ} {r t R d : ℝ} {p z : ℂ}

local notation "W" => planeNet G.net

def exterior (p : ℂ) (r : ℝ) := ball (0:ℂ) 4 \ closedBall p r

structure Core (P Q X D E : Set ℂ) (p : ℂ) (r : ℝ) : Prop where
  positive : 0 < r
  opened : IsOpen Q
  bounded : Q ⊆ ball 0 4
  first : D ⊆ Q ∩ ball p r
  kept : Q ∩ ball p r ⊆ P
  second : Q ∩ ball p r ⊆ E
  tested : X ⊆ E
  inside : E ⊆ ball p r

theorem core (m : Seamless M) (h : Vacuum Ω) (g : Core P Q X D E p r)
    (hd : Disjoint Q X) :
    chargeAt Ω (M (P ∩ Q)) (M Q) (M X) ≤
      chargeAt Ω (M D) (M E) (M (exterior p r)) := by
  have he : Disjoint E (exterior p r) := disjoint_left.mpr fun _ hz hx =>
    hx.2 (ball_subset_closedBall (g.inside hz))
  refine Tip.Covers.bound ?_ h (m.planar.locality (hd.mono_left inter_subset_right))
  refine ⟨m.planar.matrix _ (isOpen_ball.sdiff isClosed_closedBall)
    (isBounded_ball.subset sdiff_subset),m.planar.locality he,M (Q ∩ ball p r),
    m.planar.isotone g.first,m.planar.isotone (subset_inter g.kept inter_subset_left),?_,
    join_le.mpr ⟨m.planar.isotone g.second,m.planar.isotone g.tested⟩⟩
  rw [split m g.opened (isBounded_ball.subset g.bounded) p g.positive]
  exact join_le.mpr ⟨(m.planar.isotone (show Q \ closedBall p r ⊆ exterior p r from
      fun _ hz => ⟨g.bounded hz.1,hz.2⟩)).trans
    (le_join_right ..),le_join_left ..⟩

variable {ε C a b r' : ℝ} {q v : ℂ}

theorem compare (m : Seamless W) (h : Vacuum G.vacuum) (g : Rate G ε C)
    (ho : IsOpen S) (hb : Bornology.IsBounded S) (hs : Q ⊆ S)
    (hl : P ⊆ S) (hx : Disjoint S X) (hk : Core P Q X D E p r)
    (hr : 0 < r') (ht : 0 < t) (hv : t ≤ r') (he : t < ε*r')
    (h₁ : Endpoint S X q r' a) (h₂ : Endpoint S X v r' b)
    (hd : Disjoint (ball q r') (ball v t)) (hi : S ⊆ Q ∪ ball q t ∪ ball v t) :
    chargeAt G.vacuum (W P) (W S) (W X) ≤
      chargeAt G.vacuum (W D) (W E) (W (exterior p r)) +
        (ENNReal.ofReal (C*(t/r')^((1:ℝ)/2)) + ENNReal.ofReal (C*(t/r')^((1:ℝ)/2))) := by
  have ha := m.planar.locality hx
  refine (chargeAt_le_of_interval h.unit (m.planar.isotone (show P ∩ Q ⊆ P from inter_subset_left)) le_rfl
    (m.planar.locality (hx.mono_left hl)) ha).trans ?_
  exact (chargeAt_subadditive h.unit ha (m.planar.isotone inter_subset_right)
    (m.planar.isotone hs)).trans (add_le_add (core m h hk (hx.mono_left hs))
      (endpoints m h g ho hb hk.opened hs hx hr ht hv he h₁ h₂ hd hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
