module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Polar

/-! The two absolute tilts, both inverse tilts and the relative tilt are read through their own polar factorizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter
open scoped Topology InnerProductSpace
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Geometry.Pulse (bounded_develop isOpen_develop)
open UniqueCFT.Cap (rotate)

namespace Fold

variable {F L : Point → Point} {W Z : Motion H}

variable {Y : ℕ → H} {j : Joint G Y}

def Available (j : Joint G Y) (X : H) (F : Point → Point) : Prop :=
  ∃ U, Match j X F U ∧ Carries G U F

structure Basis (j : Joint G Y) (X : H) : Prop where
  rotation : ∀ t : ℝ, Available j X (rotate t)
  axis : ∀ r : ℝ, 0 < r → Available j X (boost r)

namespace Basis

variable (b : Basis j X)
include b

theorem folded (hr : 0 < r) (hs : 0 < s) (h : ℝ) :
    Available j X (fun p => boost r (nullMove 0 h 0 (boost s p))) := by
  obtain ⟨a,d,c,hd,he⟩ := decomposition hr hs h
  obtain ⟨V,h₁,h₂⟩ := b.rotation a
  obtain ⟨U,h₃,h₄⟩ := b.axis d hd
  obtain ⟨W,h₅,h₆⟩ := b.rotation c
  rw [show (fun p => boost r (nullMove 0 h 0 (boost s p))) =
    rotate a ∘ boost d ∘ rotate c from funext he]
  exact ⟨V*(U*W),h₁.mul (h₃.mul h₅),h₂.turn (h₄.roll h₆ (continuous_boost d))⟩

theorem planes : Planes G X := by
  intro u h hu _
  obtain ⟨U,hu₁,hu₂⟩ := b.axis _ (inv_pos.mpr hu)
  have hr : Available j X (second u h) := by
    have e : (fun p => boost 1 (nullMove 0 h 0 (boost u p))) = second u h :=
      funext fun p => by simp [boost,second]
    rw [← e]
    exact b.folded one_pos hu h
  obtain ⟨V,hv₁,hv₂⟩ := hr
  obtain ⟨W,hw₁,hw₂⟩ := b.axis _ hu
  have hk : Available j X (back u h) := by
    have e : (fun p => boost u⁻¹ (nullMove 0 (-h) 0 (boost 1 p))) = back u h :=
      funext fun p => by simp [boost,back,first]
    rw [← e]
    exact b.folded (inv_pos.mpr hu) one_pos (-h)
  obtain ⟨K,hk₁,hk₂⟩ := hk
  obtain ⟨Z,hz₁,hz₂⟩ := b.folded hu hu h
  refine ⟨U,V,hu₁.1,hv₁.1,hu₂,hv₂,?_,?_,?_⟩
  · rw [← mul_one U⁻¹]
    exact hu₁.relative (Match.one j X) hw₁ hw₂ (boost_inv hu)
  · have e (p : Point) : second u h (back u h p) = id p := by
      unfold second back first
      rw [boost_mul,mul_inv_cancel₀ hu.ne']
      have eq (p : Point) : boost 1 p = p := by simp [boost]
      rw [eq,nullMove_comp]
      simp [nullMove]
    rw [← mul_one V⁻¹]
    intro A B
    exact hv₁.relative (Match.one j X) hk₁ hk₂ e
  · exact hu₁.relative hv₁ hz₁ hz₂ fun p => boost_inv hu (second u h p)

end Basis
end Fold

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
