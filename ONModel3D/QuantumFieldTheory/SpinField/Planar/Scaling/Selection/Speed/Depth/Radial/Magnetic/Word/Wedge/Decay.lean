module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the allowable arm loss before the physical path and its constants. The final cutoff may depend on those constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Filter Real Expense TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (thickness)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {ν : State} {L r d j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ : ℝ}

def Uniform (ν : State) (k n : ℕ) (α b ε σ : ℝ) : Prop :=
  ∀ (m : ℕ) (M N W : ℝ), 0 ≤ M → 0 ≤ N → 0 ≤ W →
    ∀ᶠ j : ℕ in atTop, ∀ (p : Site) (L : ℕ), 1 ≤ L →
      ∀ (η : ℝ), η ≤ exp (-(24+2*log (width m))*j) →
      ∀ A : Costs m j p, Iterates ν L k α M N W ε η A → Falls ν L n b σ A

theorem improve (a : Growth ν α C) (ih : Uniform ν k n α (b/2) ε τ)
    (hk : n ≤ k) (hb : 0 < b) (hθ : 0 < θ) (hd : 4*θ ≤ b)
    (ht : 8*θ ≤ τ) (he : 8*ε ≤ α*θ) (hσ : 0 < σ)
    (hs : 2*σ ≤ α*θ/2) (hs' : 2*σ ≤ τ/2) (hs'' : 2*σ ≤ 4) :
    Uniform ν k (n+1) α b ε σ := by
  intro m M N W hM hN hW
  let Z := price M N W C k
  let H := 128*((k:ℝ)+1)*(C*(3*width m))^2
  have hZ : 0 ≤ Z := by
    have := a.constant_pos
    unfold Z price
    dsimp only
    positivity
  have hH : 0 ≤ H := by unfold H; positivity
  filter_upwards [ih m M N W hM hN hW,depth hb hθ hd m,polynomial hσ (Z+10*C^2+H) 0]
    with j hj hg ha p L hL η hη A hA d h h₁
  obtain ⟨r,u,hr,hr',hu,hv⟩ := hg p d h h₁
  have h₀ : 0 < r := by have := u.room.minimum; omega
  have hl := leading a h hM hN hW hk hθ hu he L
  have hp := previous_term a ht h₀ hr' hv (hj p L hL η hη A hA r u hr)
  have hh := tolerance_bound a h hL k hη
  refine (hA.advance n hk d h r u hr').trans ((add_le_add (add_le_add hl hp) hh).trans ?_)
  exact combine hZ (by positivity) hH hs hs' hs'' j (by simpa using ha)

theorem decay (a : Growth ν α C) (k : ℕ) :
    ∀ n ≤ k+1, ∀ b : ℝ, 0 < b →
      ∃ ε₀ > (0:ℝ), ∃ σ > (0:ℝ), ∀ ε ≤ ε₀, Uniform ν k n α b ε σ := by
  intro n
  induction n with
  | zero =>
    intro _ b _
    refine ⟨1,one_pos,1,one_pos,?_⟩
    intro ε _ m M N W _ _ _
    filter_upwards with j p L _ η _ A hA d h _
    rw [hA.zero]
    positivity
  | succ n ih =>
    intro hk b hb
    obtain ⟨ε₀,hε,τ,hτ,hh⟩ := ih (by omega) (b/2) (half_pos hb)
    let θ := min (b/4) (τ/8)
    have hθ : 0 < θ := by unfold θ; positivity
    have ht : 8*θ ≤ τ := by linarith only [show θ ≤ τ/8 from min_le_right ..]
    have hd : 4*θ ≤ b := by linarith only [show θ ≤ b/4 from min_le_left ..]
    have hα := a.pos
    refine ⟨min ε₀ (α*θ/8),by positivity,min (α*θ/4) (min (τ/4) 2),by positivity,?_⟩
    intro ε he
    apply improve a (hh ε (le_min_iff.mp he).1) (by omega) hb hθ hd ht
      (by linarith only [(le_min_iff.mp he).2]) (by positivity)
    · linarith only [min_le_left (α*θ/4) (min (τ/4) 2)]
    · linarith only [(min_le_right (α*θ/4) (min (τ/4) 2)).trans (min_le_left ..)]
    · linarith only [(min_le_right (α*θ/4) (min (τ/4) 2)).trans (min_le_right ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
