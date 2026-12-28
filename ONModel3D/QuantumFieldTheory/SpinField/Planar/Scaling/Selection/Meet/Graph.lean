module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Endpoint

/-! Stationary meeting from the common detector cylinders and
the ordinary words in the cut expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Asymptotics
open scoped Topology Classical

variable {ι E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {v : ι → F} {a w : ι → ℝ} {k N M : ℕ}
    {f : ι → FormalMultilinearSeries ℝ E E} {φ : ι → FormalMultilinearSeries ℝ E F}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Y : ι → FormalMultilinearSeries ℝ F T}
    {g : ι → FormalMultilinearSeries ℝ F F} {Z : ι → T} {P : T →L[ℝ] F}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}

/-- The cutoff keeps a reserve at the actual depth. The common-depth
growth bound and the comparison with the stationary table are both
deduced from the same decomposition. -/
theorem Decomposition.directional (h : Decomposition l y a Z cut layer)
    (ha : PositiveScale l a) (hb : BoundedCoeff l raw)
    (hc : ∀ B, cut B =O[l] fun _ => (1:ℝ))
    (hs : Reserve l a (fun B s => cut B s (Z s) - Z s))
    (he : ∀ i, Reserve l a (fun B s => cut B s (term raw i y s) - term raw i y s))
    (hr : ∀ B i, Adjacent l a (fun D => term (layer B D) i y)
      (fun s => cut B s (term raw i y s))) :
    Directional l y a raw Z cut layer :=
  ⟨hb, hc, hs, he, hr, h.opened ha⟩

variable {A H J K : Type*} [Fintype A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] [NormedAddCommGroup H] {b : ℕ}
    {C : Reference.Channel b A} {X : Reference.Detector A E} {h : E → H}
    {U : E → Reference.Reader A} {G : E → Reference.Source} {p : E → Reference.Table A}
    {u : Reference.Expansion ι A E} {z : ι → E} {q : ι → Reference.Letters A}
    {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

/-- Use the selected letter law at the stationary endpoint. The two
detector cylinders and the opened graph use the same visit and scale. -/
theorem high_order (R : Reference.Family C X h U G p) (hz : Tendsto z l (𝓝 0))
    (he : ∀ᶠ s in l, h (z s) = 0)
    (hq : Tendsto (fun s => X.read (q s)) l (𝓝 (X.read (R.letter 0))))
    (hy : y = fun s => X.read (R.letter (z s)) - X.read (q s))
    (ht : Tendsto w l (𝓝 0)) (hw : ∀ᶠ s in l, 0 < w s)
    (hk : 1 ≤ k) (hN : 0 < N) (hM : N ≤ M)
    (c : Coordinates l w P raw f φ Y g)
    (hv : v = offset P (fun s => (Y s).comp (φ s)) Z)
    (hi : ∀ᶠ m in atTop, Interior l (scale y w M) m (d m) (r m))
    (h₀ : Tests l y (p ∘ z) u d X.sites)
    (h₁ : Tests l y (p ∘ z) u d (C.support X.sites))
    (hf : ∀ᶠ s in l, f s = (X.pull C).series u s - X.series u s)
    (hd : Directional l y (scale y w M) raw Z cut layer) :
    (∃ L > (0:ℝ), ∀ᶠ s in l,
      ‖jet raw k y s - Z s‖ + ‖jet (fun t => (Y t).comp (φ t)) k y s - Z s‖ ≤
        L * (‖y s‖ ^ (k+1) + w s ^ N)) ∧
    (∃ L > (0:ℝ), ∀ᶠ s in l,
      ‖jet Y k v s - Z s‖ + ‖jet g k v s‖ ≤ L * (‖v s‖ ^ (k+1) + w s ^ N)) := by
  have hs : Small l y w := hy.symm ▸ R.small hz he hq ht (hw.mono fun _ hp => hp.le)
  exact c.endpoint hs hk hN hv (hd.raw_bound hs hw hM hN k)
    (drift_of_cylinders R hz he hs hw hN hM hi h₀ h₁ hf c.letter k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
