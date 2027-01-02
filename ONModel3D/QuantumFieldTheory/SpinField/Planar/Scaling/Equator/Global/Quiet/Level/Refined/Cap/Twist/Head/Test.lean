module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Rear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Front

/-! Attach the same exponential price to the two stable quadratic forms on the prescribed algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Cap.Belt (Paid gaps)

open Refined.Surface (State)
open Refined.Dyadic (step)
variable [TopologicalSpace.SeparableSpace H] {κ δ : ℝ}

theorem test (m : State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum κ) (g : Pair W κ c b δ i o)
    (h₁ : ∃ C : ℝ, 0 ≤ C ∧ 6*C+14 ≤ d ∧
      Chain (W (ball c i)) (W (ball c b)) (W (ball c o)) G.vacuum C)
    (h₂ : ∃ C : ℝ, 0 ≤ C ∧ 6*C+14 ≤ d ∧ Chain (W (ball c o)).commutant
      (W (ball c b)).commutant (W (ball c i)).commutant G.vacuum C)
    (hl : W (ball c o) ≤ B) (hu : (W (ball c i)).commutant ≤ L) :
    Fast.Test B G.vacuum (fun x => Window.front W x G.vacuum c b i o) d 31 ∧
      Fast.Test L G.vacuum (fun x => Window.rear W x G.vacuum c b i o) d 31 := by
  obtain ⟨l,h₀⟩ := Cap.Local.ladder m g
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ
  have hm := (m.net.placed m.scale).planar
  have h := Window.paid m hΩ hy ho g
  have he := hm.matrix _ isOpen_empty Bornology.isBounded_empty
  obtain ⟨C,hC,hp,k⟩ := h₁
  obtain ⟨D,hD,hq,j⟩ := h₂
  constructor
  · have hi := hm.isotone (empty_subset (ball c i))
    refine ⟨Cap.Head.affine w l h hl hi (hm.locality (by simp)) he,
      k.polynomial hC w l h hl hi hp,?_⟩
    intro x hx V A hv ha ht
    exact Passage.front m.net m.circles hr m.scale c g.cuts.pos g.cuts.lower g.cuts.upper hΩ
      ((Survey.stream hx hv ha ht).mono hl)
  have l' := l.dual w h₀
  have h' := Cap.Local.paid_opposite l.first l.last hΩ h
  have hi : W ∅ ≤ (W (ball c o)).commutant := hm.locality (by simp)
  have hj : Apart (W ∅) (W (ball c b)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact hm.isotone (empty_subset _)
  refine ⟨Cap.Head.affine w l' h' hu hi hj he,j.polynomial hD w l' h' hu hi hq,?_⟩
  intro x hx V A hv ha ht
  exact rear m.net m.circles hr m.scale c g.cuts.pos g.cuts.lower g.cuts.upper hΩ
    ((Survey.stream hx hv ha ht).mono hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
