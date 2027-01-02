module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Refinement.Estimate

/-! One cutoff and one positive price allowance suffice throughout all the requested degrees. Absorb the diagram size in the common lower bound for the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {s : ℕ} {x : X} {T : FormalMultilinearSeries ℝ X X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ} {D : ℝ} {R : ℕ → F.Tone → ℝ}

open Rebase (price probeAt)
open Contact (probe fraction)
open Meet.Weight (start)

variable {q : ℕ} {η η' : ℝ}

variable (h : Contact.Ordinary l F b P N p R ε D K c)
    (hp : ∀ s j w, Arm.Graded (p s j w))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) (hm : Margin ε b.inner b.outer)
    (hσ : 0 < σ) (hc : 4*σ ≤ c)
include h hp hA hB hm hσ hc

theorem degree (hq : q ≤ k) :
    ∃ D' ≥ (1:ℝ), ∃ η > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D' (F.size t)) (N s), Order p b ε s j t k q η σ := by
  obtain ⟨D₀,h₀,A,_,ha⟩ := window h hp hA hB hm q hσ hc
  obtain ⟨D₁,h₁,hb⟩ := Refinement.absorb F hσ A
  refine ⟨max D₀ D₁,h₀.trans (le_max_left ..),_,allowance_pos q hσ,?_⟩
  filter_upwards [ha] with s hs t ht j hj T hT he x hx g hg
  obtain ⟨hr,hu⟩ := mem_Icc.mp hj
  have hu₀ := (Layer.later (F.size_nonneg t) (le_max_left _ _)).trans hr
  have hu₁ := (Layer.later (F.size_nonneg t) (le_max_right _ _)).trans hr
  exact (hs t ht j (mem_Icc.mpr ⟨hu₀,hu⟩) T hT ((price_le T hq).trans he) x hx g
    (fun w hw => (test_le _ hq).trans (hg w hw))).trans (hb t j hu₁)

theorem uniform (k : ℕ) :
    ∃ D' ≥ (1:ℝ), ∃ η > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D' (F.size t)) (N s), ∀ q ≤ k, Order p b ε s j t k q η σ := by
  suffices ∀ r ≤ k, ∃ D' ≥ (1:ℝ), ∃ η > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D' (F.size t)) (N s), ∀ q ≤ r, Order p b ε s j t k q η σ
    from this k le_rfl
  intro r
  induction r with
  | zero =>
    intro hr
    obtain ⟨D₀,h₀,η,hη,ha⟩ := degree h hp hA hB hm hσ hc hr
    refine ⟨D₀,h₀,η,hη,?_⟩
    filter_upwards [ha] with s hs t ht j hj q hq
    rw [Nat.eq_zero_of_le_zero hq]
    exact hs t ht j hj
  | succ r ih =>
    intro hr
    obtain ⟨D₀,h₀,η,hη,ha⟩ := degree h hp hA hB hm hσ hc hr
    obtain ⟨D₁,h₁,μ,hμ,hb⟩ := ih (Nat.le_of_succ_le hr)
    refine ⟨max D₀ D₁,h₀.trans (le_max_left ..),min η μ,lt_min hη hμ,?_⟩
    filter_upwards [ha,hb] with s hs hu t ht j hj q hq
    obtain ⟨hv,hw⟩ := mem_Icc.mp hj
    rcases hq.eq_or_lt with rfl|hl
    · exact (hs t ht j (mem_Icc.mpr
        ⟨(Layer.later (F.size_nonneg t) (le_max_left ..)).trans hv,hw⟩)).mono (min_le_left ..)
    exact (hu t ht j (mem_Icc.mpr
      ⟨(Layer.later (F.size_nonneg t) (le_max_right ..)).trans hv,hw⟩) q (Nat.le_of_lt_succ hl)).mono
        (min_le_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end
