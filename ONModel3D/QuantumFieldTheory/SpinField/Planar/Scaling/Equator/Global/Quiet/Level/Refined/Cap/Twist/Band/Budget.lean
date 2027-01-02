module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Price

/-! Ordinary information costs on strict gaps. Passing to an
arbitrary smaller inner region uses finiteness on the larger
gap even after preparation. -/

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

variable {Y : H →L[ℂ] H} {C : ℝ}

def Budget (L : VonNeumannAlgebra H) (Ω : H) (X P : VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∀ Y ∈ L.commutant, ‖Y‖ ≤ Real.exp s → ‖Y Ω‖ = 1 →
    mutualInfo (Y Ω) X P ≤ C * s^30

theorem Budget.price (h : Budget B Ω P Q C) (hc : 0 ≤ C) :
    Rail.Budget B Ω P Q :=
  ⟨C,hc,fun s hs _ hy hn hx _ => h s hs _ hy hn hx⟩

theorem empty_price (m : Seamless M) (E : Set ℂ) (B : VonNeumannAlgebra H) (Ω : H) :
    Rail.Budget B Ω (M E).commutant (M ∅) := by
  have hx : Apart (M E).commutant (M ∅) := anti (m.planar.isotone (empty_subset _))
  refine ⟨0,le_rfl,fun _ _ _ _ _ hy hi => ?_⟩
  rw [mutual_swap hy hx,Parity.empty_information hy
    (m.planar.matrix _ isOpen_empty Bornology.isBounded_empty)
    (m.planar.locality (by simp)) hx.symm (hi.swap hy hx),zero_mul]

variable [TopologicalSpace.SeparableSpace H]

theorem Gap.prepared (g : Gap I E) (m : Mesh.Input M Ω)
    (hy : Y ∈ (M E).commutant) (hx : ‖Y Ω‖ = 1) :
    FiniteInfo (Y Ω) (M E).commutant (M I) := by
  have hi := m.net.planar.isotone g.subset
  have hh : Apart (M E).commutant (M I) := anti hi
  exact (Local.prepared_gap (UniqueCFT.Entropy.PulseWord.Algebra.vacuum m.unit)
    (g.matrix m) (m.net.planar.matrix _ g.outer g.bounded) hi (g.beyond m) (g.cyclic m)
    (g.finite m) hy hx).swap hx hh.symm

theorem Gap.budget (g : Gap I E) (m : Mesh.Input M Ω)
    (k : Rail.Budget (M E) Ω (M E).commutant (M I)) :
    ∃ C ≥ (0:ℝ), Budget (M E) Ω (M E).commutant (M I) C := by
  obtain ⟨C,hC,hk⟩ := k
  exact ⟨C,hC,fun s hs _ hy hn hx => hk s hs _ hy hn hx (g.prepared m hy hx)⟩

theorem Budget.smaller (h : Budget (M E) Ω (M E).commutant (M I) C)
    (m : Mesh.Input M Ω) (g : Gap I E) (hi : P ≤ M I) :
    Budget (M E) Ω (M E).commutant P C :=
  fun s hs _ hy hn hx => ((g.prepared m hy hx).mutual_mono hx hi).trans (h s hs _ hy hn hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band
end
