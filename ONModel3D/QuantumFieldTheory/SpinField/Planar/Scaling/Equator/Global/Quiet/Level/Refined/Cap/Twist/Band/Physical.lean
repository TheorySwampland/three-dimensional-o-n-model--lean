module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Transport

/-! Scale-independent ordinary prices for a terminal piece inside
a fixed fraction of its outer disk. The inner region can be empty,
so no choice of an inscribed disk is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open UniqueCFT.Entropy.Sweep (PlanarRigid)
open Read.Dyadic (Regional)

theorem concentric (c : ℂ) (hi : 0 < i) (ho : i < o) : Gap (ball c i) (ball c o) :=
  ⟨isOpen_ball,isOpen_ball,isBounded_ball,⟨c,mem_ball_self (hi.trans ho)⟩,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball ho)⟩

variable [TopologicalSpace.SeparableSpace H]
local notation "W" => planeNet G.net

theorem uniform (m : Mesh.Input W G.vacuum) (hc : Corner.Circles G)
    (hr : Regional G) (hd : Cell.Dilates G) (ht : PlanarRigid G.vacuum W)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0:ℝ) 1) :
    ∃ C ≥ (0:ℝ), ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ E ⊆ ball c (r*ρ),
      Budget (W (ball c r)) G.vacuum (W (ball c r)).commutant (W E) C := by
  obtain ⟨C,hC,h⟩ := (concentric 0 hρ.1 hρ.2).budget m
    (Rail.disk m.net hc hr _ hρ.1 hρ.2)
  refine ⟨C,hC,fun c r hr E he => ?_⟩
  have hi := concentric c (mul_pos hr hρ.1) (mul_lt_of_lt_one_right hr hρ.2)
  exact ((h.scale hd hr).translate ht c).smaller m hi (m.net.planar.isotone he)

omit [TopologicalSpace.SeparableSpace H] in
theorem empty (m : Mesh.Input M Ω) (g : Gap E O) (he : E.Nonempty)
    {C : ℝ} (hc : 0 ≤ C) (h : Budget (M O) Ω (M O).commutant (M E) C) :
    Gap ∅ E ∧ Rail.Prices (M ∅) (M E) (M O) Ω := by
  exact ⟨⟨isOpen_empty,g.inner,g.bounded.subset g.subset,he,by simp⟩,
    empty_price m.net E _ Ω,h.price hc,empty_price m.net O _ Ω⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band
end
