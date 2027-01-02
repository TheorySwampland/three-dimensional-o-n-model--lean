module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Price

/-! Choose a fixed reference constant before the domain multiple. Changing the depth index preserves the original layer and its reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Filter Real Critical NonGaussian Reference Recovery.Letter WordJet Network
open TreeJet (Baseline Consistent table late late_high Production)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {A X : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ α C : ℝ}
    {m : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

open Relay.Positive (Priced)
open Trace.Dilate (depth layer)

theorem reference (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C)
    (hu : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β lab) :
    ∃ L₀ ≥ 1, ∃ n₀ ≥ 1, ∃ M ≥ (1:ℝ), ∀ c ≥ 1, ∀ k : ℕ, ∀ a > (0:ℝ), ∀ᶠ z in late l T,
      Priced ν ψ e ξ τ ζ β (U ∘ layer c) (q z.1 (-(z.2:ℤ))) m L₀ n₀ k a M z.1 (c*z.2) := by
  obtain ⟨L₀,hL₀,n₀,hn₀,M,hM,hpair⟩ := Positive.lower hν hf hζ
  refine ⟨L₀,hL₀,n₀,hn₀,M,hM,?_⟩
  intro c hC k a hₐ
  obtain ⟨D,hD,hupper⟩ := Expense.marker_bound lab
  obtain ⟨v⟩ := Expense.price ha hm (div_pos (TreeJet.Leaf.rootRate_pos k hₐ) (by norm_num : (0:ℝ) < 10))
  have hp := Dilate.production hu.production hC
  have hi := Dilate.internal hu.internal hC
  have hd := TreeJet.later_iff.mpr (Expense.depth v hp hc hi hu.respects 1 k 1 M D)
  have hh := Dilate.higher (l := l) (T := T) hC
  filter_upwards [hh.eventually hd,hh.eventually (late_high.eventually
    (TreeJet.Leaf.inverse_root k hₐ (le_refl (1:ℝ))))]
    with z hz hroot L hl P hP x hx n hn h
  have he := Dilate.exact_layer hC z.2
  have he' : ∀ S, Profile.base ∘ Profile.test (U ∘ layer c) z.1 (-((c*z.2:ℕ):ℤ)) (S := S) =
      mean (q z.1 (-(z.2:ℤ))) S := by
    rw [← he]
    exact hu.base _ _
  exact h.price hz hM hD hupper hmark (hu.baseline _ _) (hu.consistent _ _) he'
    (hL₀.trans hl) P hP.covariant hP.draw hx (hpair hl hP _ hn) hroot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
