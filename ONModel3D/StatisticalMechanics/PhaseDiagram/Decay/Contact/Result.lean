module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.ConvexFirst
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.ConvexFourth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Source

/-! The contact inequality of a boundary state, summable/contact.md (1): the facts on
finite graphs give the split, and the split with the spectral bound gives the touch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open LayerBridge.Capacity (exchange)

/-- The facts on every finite graph. -/
theorem facts {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} (u v : E → I)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (S : Finset I) {f : I → ℝ} (hf : ∀ x, 0 ≤ f x) (B : Finset I) {t : ℝ} (ht : 0 < t) :
    Facts u v (Path.width N) hJ i j k S f B t := by
  have hN : 2 ≤ N.val := by
    by_contra! h
    exact hij (Fin.ext (by have := i.2; have := j.2; omega))
  exact {
    mass := Path.bridge_one hN u v hJ hij S hf
    field := Path.bridge_field hN u v hJ hij S hf t ht
    zero := Path.reading_zero hN u v hJ S B hf
    signal := Path.reading_signal hN u v hJ hij S B hf t ht
    first := Spectrum.first hij hJ hf ht
    fourth := Spectrum.fourth hij hJ hf ht
    square := fun s hs _ a ha => Path.reading_core hN u v hJ hij hik hjk S B hf s hs a ha }

/-- The split of the contact, without inputs. -/
theorem split (N : ℕ+) : Split N :=
  split_of (Path.width_nonneg N) fun _ _ _ _ _ u v J hJ _ _ _ hij hik hjk S _ hf B _ ht =>
    facts u v J hJ hij hik hjk S hf B ht

/-- The contact inequality of every boundary state. -/
theorem touch_bound {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : Threshold.BoundaryState β ν) (hN : 3 ≤ N.val) (hij : i ≠ j) : Combine.Touch i j ν :=
  Combine.touch_of_split h hN hij (split N) (Spectrum.spectral N)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
