module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slit estimate applies to one of the measured pieces.
The conditioning region is regularized after the previous pieces
have been adjoined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

open Set Metric Clearance
open scoped Topology Classical

variable {s R : ℝ} {i j : ℂ × ℝ} {K J L : Finset (ℂ × ℝ)} {n m : ℕ}
    {P : Finset ℂ} {p z : ℂ} {N S T : Set ℂ}

open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Dyadic (Detects)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {Y : H →L[ℂ] H} {u C : ℝ}

def Price (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (m : ℕ) (C : ℝ) : Prop :=
  ∀ (N S T : Set ℂ) (c : ℂ) (d b : ℝ), Transverse.Geometry N S T c d →
    ∀ g : Read.Cut.Chart N c d b (m*2),
    1000*beta (Clearance.width m)*(1+g.cross.C) ≤ 1 → 1000*beta (Clearance.width m)*d ≤ g.cross.margin →
    ∀ (p : ℂ) (r : ℝ), 0 < r → ball c (2*d) ⊆ ball p r →
    ∀ u : ℝ, 1 ≤ u → ∀ Y ∈ (M (ball p r)).commutant, ‖Y‖ ≤ Real.exp u → ‖Y Ω‖ = 1 →
      chargeAt (Y Ω) (M N) (join (M N) (M T)) (M S) ≤
        ENNReal.ofReal (C * (1+|Real.log b|)^30 * u^30)

theorem price (h : Detects M Ω) (m : ℕ) : ∃ C, 0 < C ∧ Price M Ω m C :=
  h (beta (Clearance.width m)) (div_pos (Clearance.width_pos _) (by norm_num)) (m*2)

def Test (M : Set ℂ → VonNeumannAlgebra H) (x : H) (m : ℕ) (p : ℂ) (s C : ℝ) : Prop :=
  ∀ (N S T : Set ℂ) (c : ℂ), Transverse.Geometry N S T c (s/4) →
    ∀ g : Read.Cut.Chart N c (s/4) (s^12) (m*2),
    1000*beta (Clearance.width m)*(1+g.cross.C) ≤ 1 → 1000*beta (Clearance.width m)*(s/4) ≤ g.cross.margin →
    ball c (2*(s/4)) ⊆ ball p (100*s) →
    chargeAt x (M N) (join (M N) (M T)) (M S) ≤ ENNReal.ofReal C

theorem Price.test (h : Price M Ω m C) (hs : 0 < s) (hu : 1 ≤ u)
    (hY : Y ∈ (M (ball p (100*s))).commutant) (he : ‖Y‖ ≤ Real.exp u) (hy : ‖Y Ω‖ = 1) :
    Test M (Y Ω) m p s (C * (1+|Real.log (s^12)|)^30 * u^30) :=
  fun N S T c hf k h₁ h₂ hi => h N S T c _ _ hf k h₁ h₂ p _ (by positivity) hi u hu _ hY he hy

theorem Row.part (h : Row L p s N S T) (w : Seamless M)
    (f : Fine s (Clearance.width m) R) (g : Family L s R m)
    (hc : Test M x m p s C) (hy : ‖x‖ = 1)
    (hs : ∀ z ∈ S, ∀ v ∈ S, dist z v ≤ s/16) :
    charge M x N S T ≤ ENNReal.ofReal C := by
  rcases S.eq_empty_or_nonempty with rfl|⟨c,hh⟩
  · rw [h.empty w hy]
    exact bot_le
  have hv := f.pos
  have hd : 0 < s/4 := by positivity
  let U := interior (closure N)
  have hr : M U = M N :=
    (Transverse.regularize w h.open₀ h.bounded₀ (h.edge₀.circles g hv) c hd).1
  have hl : Edge L U := (frontier_interior_subset.trans frontier_closure_subset).trans h.edge₀
  obtain ⟨k,h₁,h₂⟩ := family_chart f g c (N := U) interior_closure_idem hl
  have ht : Transverse.Geometry U S T c (s/4) := by
    refine ⟨isOpen_interior,h.bounded₀.closure.subset interior_subset,h.open₁,h.bounded₁,
      h.open₂,h.bounded₂,(h.disjoint₁.closure_left h.open₁).mono_left interior_subset,
      (h.disjoint₂.closure_left h.open₂).mono_left interior_subset,hh,?_,?_,⟨k.cross⟩⟩
    · exact fun z hz => mem_closedBall.mpr (by linarith only [hs z hz c hh])
    intro z hz hb
    linarith only [h.far c hh z hz,mem_closedBall.mp hb,dist_comm c z,hv]
  have hi : ball c (2*(s/4)) ⊆ ball p (100*s) := by
    intro z hz
    exact mem_ball.mpr (by linarith only [dist_triangle z c p,h.near c hh,mem_ball.mp hz,hv])
  rw [charge,← hr]
  exact hc _ _ _ _ ht k h₁ h₂ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece
