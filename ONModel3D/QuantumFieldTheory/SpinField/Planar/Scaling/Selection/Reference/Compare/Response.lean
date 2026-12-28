module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Varying
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Response

/-! Recover all fixed response columns by triangular induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Asymptotics Filter Real Meet Meet.Green Meet.Resolvent Meet.Trajectory
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ C K : ℝ} {l : Filter ι} {z z' : ι → ℤ → H}
    {A : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}


variable {L R : H →L[ℝ] G} {ρ : ℝ} {U V : ι → ℤ → H →L[ℝ] G}
    {n : ι → ℕ} {δ : ι → ℝ}

variable {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}
    {W : ι → X × Sequence G →L[ℝ] Sequence H}
    {p : ι → FormalMultilinearSeries ℝ X (Sequence H)} {k : ℕ}

theorem column (hp : Growth l (fun s => layer (p s))) (v : Fin k → X) :
    Mild l (fun s i => p s k v i) :=
  ((hp k).norm.mul (Mild.const l (∏ j, ‖v j‖))).mono (Eventually.of_forall
    fun s i => (layer (p s) i k).le_opNorm v)

theorem source (hq : Growth l q)
    (ht : ∀ i d w, ∃ y, Tendsto (fun s => q s i d w) l (𝓝 y))
    (h₁ : ∀ s i, q s i 1 = 0)
    (hp : ∀ d < k, ∀ w i, ∃ y, Tendsto (fun s => p s d w i) l (𝓝 y))
    (i : ℤ) (v : Fin k → X) :
    ∃ y, Tendsto (fun s => (q s i).comp (adjacent (p s) i) k v) l (𝓝 y) := by
  refine composed (hq.fixed i) (ht i) (fun s => h₁ s i) ?_ v
  intro d hd w
  obtain ⟨y,hy⟩ := hp d hd w i
  obtain ⟨z,hz⟩ := hp d hd w (i+1)
  exact ⟨(y,z),hy.prodMk_nhds hz⟩

/-- Each column has its own fixed-row limit along the given filter.
The argument uses only pointwise source limits and degreewise bounds. -/
theorem fixed [CompleteSpace H] [l.NeBot] {M : Mode L R P ρ K}
    (hm : Right M) {D : H →L[ℝ] X} (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hn : Tendsto n l atTop)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (h : Solution l D n U V W γ) (hq : Growth l q)
    (ht : ∀ i d w, ∃ y, Tendsto (fun s => q s i d w) l (𝓝 y))
    (h₁ : ∀ s i, q s i 1 = 0) (k : ℕ) (v : Fin k → X) (j : ℤ) :
    ∃ x, Tendsto (fun s => response W n q s k v j) l (𝓝 x) := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    refine varying hm hD hρ hK hn hd he (column (h.growth hq h₁) v) ?_ (fun i => ?_) j
    · refine ⟨FormalMultilinearSeries.id ℝ X 0 k v,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [h.solves] with s hs
      rw [response_eq h₁]
      symm
      exact (hs _).1
    obtain ⟨y,hy⟩ := source hq ht h₁ ih i v
    refine ⟨y,hy.congr' ?_⟩
    filter_upwards [h.step h₁,hn.eventually (eventually_ge_atTop i.natAbs)] with s hs hi
    exact (hs i hi k v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
