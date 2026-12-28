module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Path

/-! From adjacent-depth estimates and stationary predictions to high-order
agreement of the magnetic table and drift at the start of a short path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Filter

variable {ι α E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {v : ι → F} {w : ι → ℝ} {k N M : ℕ}
    {X : α → E} {K : α → α} {p : ι → α}
    {f : ι → FormalMultilinearSeries ℝ E E} {φ : ι → FormalMultilinearSeries ℝ E F}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Y : ι → FormalMultilinearSeries ℝ F T}
    {g : ι → FormalMultilinearSeries ℝ F F} {Z : ι → T} {P : T →L[ℝ] F}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}

/-- Meeting at the real stationary endpoint. Both laws use identical
last rings for the prediction. The letter law is used at order zero only.
There is no restriction on how the speed compares to the displacement. -/
theorem high_order (h : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hk : 1 ≤ k)
    (hN : 0 < N) (hM : N ≤ M) (c : Coordinates l w P raw f φ Y g)
    (hv : v = offset P (fun s => (Y s).comp (φ s)) Z)
    (hm : Mixed l y (scale y w M) X K p f)
    (hd : Estimate l (scale y w M) raw Z cut layer)
    (hp : Prediction l y (scale y w M) Z cut layer) :
    (∃ C > (0:ℝ), ∀ᶠ s in l,
      ‖jet raw k y s - Z s‖ + ‖jet (fun t => (Y t).comp (φ t)) k y s - Z s‖ ≤
        C * (‖y s‖ ^ (k+1) + w s ^ N)) ∧
    (∃ C > (0:ℝ), ∀ᶠ s in l,
      ‖jet Y k v s - Z s‖ + ‖jet g k v s‖ ≤ C * (‖v s‖ ^ (k+1) + w s ^ N)) :=
  c.endpoint h hk hN hv (hd.raw_bound hp h hw hM hN k) (hm.drift c.letter h hM k)

/-- Specialize to quadratic speed error, uniformly in the short path
table weights. This is the starting estimate of Path.Flow.Bounds. -/
theorem path_start {U : ℝ → Type*} [∀ r, NormedAddCommGroup (U r)]
    [∀ r, NormedSpace ℝ (U r)]
    (h : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hk : 1 ≤ k) (hM : 2 ≤ M)
    (c : Coordinates l w P raw f φ Y g)
    (hm : Mixed l y (scale y w M) X K p f)
    (hd : Estimate l (scale y w M) raw Z cut layer)
    (hp : Prediction l y (scale y w M) Z cut layer)
    (A : ι → Path.Flow F U)
    (ha : ∀ᶠ s in l, OnPath (A s) k (Y s) (g s) (Z s)
      (offset P (fun t => (Y t).comp (φ t)) Z s)) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ r ∈ Set.Ioc (0:ℝ) 1,
      ((A s).table r).gap (A s).v 0 + ‖(A s).drift.actual ((A s).v 0)‖ ≤
        C * (‖(A s).v 0‖ ^ (k+1) + w s ^ 2) :=
  c.path h hk A ha (hd.raw_bound hp h hw hM (by decide) k) (hm.drift c.letter h hM k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
