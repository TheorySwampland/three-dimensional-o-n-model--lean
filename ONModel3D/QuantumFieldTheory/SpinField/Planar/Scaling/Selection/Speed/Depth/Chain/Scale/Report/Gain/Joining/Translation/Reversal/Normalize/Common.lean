module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Analytic

/-! A single factor independent of the mark works for every test and every smaller disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)

variable {s δ K : ℝ} {z : ℂ}
    {a : ℝ → ℂ} {p : Factor} {u v : ℝ → Finset Site → ℂ}
    {G L Q : ℂ → Finset Site → ℂ}

structure Common (s : ℝ) (a : ℝ → ℂ) (p : Factor) : Prop where
  regular : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ (effective Z p) z
  axis : ∀ᶠ x : ℝ in 𝓝 0, a x * effective Z p x = 1

theorem common (hs : 0 < s)
    (hu : ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) Z.zone = 1)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (a x).im = 0)
    (hQ : ∀ z, Q z ∅ = 1)
    (hq : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone Q)
    (hw : ∀ X ⊆ Z.zone, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      (x:ℂ)^X.card * u x X = a x * Q x X) :
    ∃ p : Factor, Common Z s a p := by
  obtain ⟨p,hp,h⟩ := factor hs hu he hr hQ hq hw
  have heq := effective_eq Z hQ hp
  exact ⟨p,fun z hz => by rw [heq,hp]; exact total_regular (hq z hz),
    by rw [heq]; exact h⟩

variable {Z}

theorem Common.mono {r : ℝ} (h : Common Z s a p) (hr : r ≤ s) : Common Z r a p :=
  ⟨fun z hz => h.regular z (ball_subset_ball hr hz),h.axis⟩

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

theorem Common.input (h : Common Z s a p) (F : Test A)
    (hs : 0 < s) (hd : Z.Disk δ K) (hs' : s ≤ δ)
    (h₀ : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hu : ∀ᶠ x : ℝ in 𝓝 0, Z.partition x = evaluate (x:ℂ) (u x) Z.zone)
    (hv : ∀ᶠ x : ℝ in 𝓝 0, numerator Z F x = evaluate (x:ℂ) (v x) Z.zone)
    (hg : Match Z.zone a u G) (hl : Match Z.zone a v L)
    (hG : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone G)
    (hL : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone L) :
    ∀ z ∈ ball (0:ℂ) s, Input (tilt Z p) F z (G z) (L z) := by
  have ht := real_input Z F h.axis h₀ hu hv hg hl
  intro z hz
  refine ⟨?_,?_,?_⟩
  · exact extend (f := fun t => G t ∅) (g := fun _ => 1) hs
      (fun t h' => hG _ h' ∅ (empty_subset _)) (fun _ _ => analyticAt_const)
      (ht.mono fun _ hh => hh.empty) hz
  · refine extend (f := (tilt Z p).partition) (g := fun t => evaluate t (G t) Z.zone)
      hs ?_ (fun t h' => Normalize.regular (hG t h')) (ht.mono fun _ hh => hh.denominator) hz
    intro t ht'
    rw [show (tilt Z p).partition = fun w => effective Z p w * Z.partition w
      from funext (partition Z p)]
    exact (h.regular t ht').mul (partition_regular Z hd (ball_subset_ball hs' ht'))
  refine extend (f := numerator (tilt Z p) F) (g := fun t => evaluate t (L t) Z.zone)
    hs ?_ (fun t h' => Normalize.regular (hL t h')) (ht.mono fun _ hh => hh.numerator) hz
  intro t ht'
  rw [show numerator (tilt Z p) F = fun w => effective Z p w * numerator Z F w
    from funext (numerator_scale Z p F)]
  exact (h.regular t ht').mul (numerator_regular Z F hd (ball_subset_ball hs' ht'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
