module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Strong

import UniqueCFT.Entropy.Planar.Development
import UniqueCFT.Entropy.Pulse.Hull
import UniqueCFT.Entropy.Pulse.Exhaustion

/-! Removal of the three interior cutoffs on one physical net. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H}
  {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}

private theorem inner (N : Net H) (Ω : H) {A : Set ℂ} (hA : IsOpen A) :
    ∃ B : ℕ → Set ℂ, (∀ j, IsOpen (B j)) ∧ (∀ j, closure (B j) ⊆ A) ∧
      Inner Ω (fun j => planeNet N (B j)) (planeNet N A) := by
  obtain ⟨V,_,hc,hv,hN⟩ := exists_exhaustion N (UniqueCFT.Geometry.Pulse.isOpen_develop hA)
  choose C hC _ hs hi using fun n => interior_development hA (hc n) (hv n)
  refine ⟨C,hC,hs,limitHull.inner ?_ (fun n => planeNet_monotone N (subset_closure.trans (hs n))) Ω⟩
  rw [planeNet_open N hA]
  exact hN.trans (limitHull.mono fun n => by
    rw [planeNet_open N (hC n)]
    exact N.mono (subset_closure.trans (hi n)))

/-- Strong implementation on relatively compact subwindows suffices for
the open disk and the two open probes. All three exhaustions use one filter. -/
theorem strong_interior (hm : PlanarLocal (planeNet N)) {D L R : Set ℂ}
    (hD : IsOpen D) (hL : IsOpen L) (hR : IsOpen R) (hd : Disjoint R (D ∪ L))
    (h : ∀ {d a b : Set ℂ}, IsOpen d → IsOpen a → IsOpen b →
      closure d ⊆ D → closure a ⊆ L → closure b ⊆ R →
      Light.Strong l ρ Ω (planeNet N b) (join (planeNet N d) (planeNet N a))) :
    Light.Strong l ρ Ω (planeNet N R) (join (planeNet N D) (planeNet N L)) := by
  obtain ⟨B,hB,hBR,hRi⟩ := inner N Ω hR
  have hdis := disjoint_union_right.mp hd
  exact Light.Strong.of_left hRi ((hm.locality hdis.1).join_right (hm.locality hdis.2)) fun j => by
    obtain ⟨A,hA,hAL,hLi⟩ := exhausts N Ω L hL (planeNet N D)
    apply Light.Strong.of_right hLi
    intro i
    obtain ⟨C,hC,hCD,hDi⟩ := exhausts N Ω D hD (planeNet N (A i))
    rw [join_comm (planeNet N D)]
    apply Light.Strong.of_right hDi
    intro k
    rw [join_comm (planeNet N (A i))]
    exact h (hC k) (hA i) (hB j) (hCD k) (hAL i) (hBR j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
