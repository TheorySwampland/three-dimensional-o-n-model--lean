module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Shift

/-! A translation law for the same trajectory whose coefficients have fixed-row limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

variable {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}
    {z w : ℤ → H}

variable {p : ℤ → FormalMultilinearSeries ℝ X H}
    {Q : FormalMultilinearSeries ℝ (H × H) G}

variable {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence H)} {δ : ι → ℝ} {n : ι → ℕ}
    {U V : ι → ℤ → H →L[ℝ] G}

/-- An actual sequence of finite-window expansions and its unique limiting
orbit. In these detector coordinates the induced step is tangent to identity. -/
structure Motion (l : Filter ι) (D : H →L[ℝ] X)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence H))
    (p : ℤ → FormalMultilinearSeries ℝ X H) : Prop where
  limit : ∀ i, Converges l (fun s => layer (r s) i) (p i)
  centered : ∀ i, p i 0 = 0
  pin : D.compFormalMultilinearSeries (p 0) = FormalMultilinearSeries.id ℝ X 0
  linear : ∀ i, p i 1 = p 0 1
  shift : ∀ i, p (i+1) = (p i).comp (D.compFormalMultilinearSeries (p 1))

theorem motion [l.NeBot] (hm : Right M) (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hn : Tendsto n l atTop) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hq : Growth l q) (hQ : ∀ i, Converges l (fun s => q s i) Q)
    (h₁ : ∀ s i, q s i 1 = 0)
    (hr : Growth l (fun s => layer (r s))) (hz : ∀ s, r s 0 = 0)
    (hp : ∀ k v j, ∃ x, Tendsto (fun s => r s k v j) l (𝓝 x))
    (hc : ∀ k v, ∀ᶠ s in l, D (r s k v 0) = FormalMultilinearSeries.id ℝ X 0 k v)
    (ht : ∀ i, ∀ᶠ s in l, ∀ k v, observation (U s) (V s) i (r s k v) =
      (q s i).comp (adjacent (r s) i) k v) :
    ∃ p, Motion l D r p := by
  choose u hu using fun i => limits (hr.fixed i) (fun k v => hp k v i)
  have h := pass hn hd he hq hQ hr hu ht
  have hs : Q 1 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    refine tendsto_nhds_unique (hQ 0 1 v) (tendsto_const_nhds.congr ?_)
    intro s
    exact (DFunLike.congr_fun (h₁ s 0) v).symm
  have hu₀ (i : ℤ) : u i 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    refine tendsto_nhds_unique (hu i 0 v) (tendsto_const_nhds.congr ?_)
    intro s
    rw [layer_apply,hz]
    rfl
  have ha : D.compFormalMultilinearSeries (u 0) = FormalMultilinearSeries.id ℝ X 0 := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro v
    refine tendsto_nhds_unique ((hu 0).linear D k v) (tendsto_const_nhds.congr' ?_)
    exact (hc k v).mono fun _ h => h.symm
  exact ⟨u,hu,hu₀,ha,h.linear hm hρ hK hs,h.shift_eq hm hD hρ hK hs ha (hu₀ 1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
