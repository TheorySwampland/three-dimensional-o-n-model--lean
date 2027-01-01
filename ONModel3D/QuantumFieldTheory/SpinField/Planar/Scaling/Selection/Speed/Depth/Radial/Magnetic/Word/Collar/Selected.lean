module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Claim

/-! Choose the precision and radii on a diverging subsequence, then return a uniform all-depth statement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {K : Reference.Channel (width m) A} {q : Letters A}
    (hi : Meet.Mixing.Interior K)


open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (shell)
open Magnetic.Word.Probe (Reads)
open Meet.Erase (inputs)
open Magnetic.Word.Survey (ring)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {l : Filter ℕ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {I J : Type} [Fintype I] [Fintype J]
    {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    {F : (↥S → A) → I → ℝ} {G : (↥S → A) → J → ℝ}

open Magnetic.Word.Survey (LocalDensity Projects Ancestor sparseCost)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Screen (order)
variable {C₀ S₀ R₀ : ℝ} {M p h : ℕ}

variable {L : Filter ℕ} {J₀ : ℕ → ℕ}

omit [Nonempty A] [StandardBorelSpace A] in
theorem starts (ha : Ancestor L (Probe.scale J₀) T z U)
    (hj : Tendsto J₀ L atTop) (ht : ∀ᶠ s in L, J₀ s ≤ T s) (k B m : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ᶠ s in L, Starts (z s (-(J₀ s:ℤ))) U B m s (J₀ s) k n C := by
  obtain ⟨C,hC,he⟩ := ha (order k) (capacity B m) (capacity_pos B m)
  refine ⟨C,hC,fun n => ?_⟩
  filter_upwards [he n,hj.eventually_ge_atTop 1,ht] with s hs h₀ h₁ x hx
  rw [Probe.window_eq] at hs
  exact hs (-(J₀ s:ℤ)) (by
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast capacity_pos B m)))
    (by omega) (by omega) x hx

omit [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A] in
theorem costs (h : Survey.Broad l T U) (hl : L ≤ l)
    (hj : Tendsto J₀ L atTop) (ht : ∀ᶠ s in L, J₀ s ≤ T s) (k p B : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ s in L, Costs U s (J₀ s) k p B C := by
  obtain ⟨C,hC,D,hD⟩ := h k p B
  refine ⟨C,hC,?_⟩
  filter_upwards [hD.filter_mono hl,hj.eventually_ge_atTop D,ht] with s hs h₀ h₁ x hx S hS I _ F
  exact hs _ (mem_Icc.mpr ⟨h₀,h₁⟩) x hx S hS F.mass ⟨F.nonneg,F.one⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
