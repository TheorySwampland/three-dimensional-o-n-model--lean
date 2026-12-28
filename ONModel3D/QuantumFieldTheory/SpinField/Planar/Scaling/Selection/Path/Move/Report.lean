module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Common

/-! Uniform tests on the common last rings suffice for all graph
weights. The test variable, graph and actual pair of visits remain on
one product filter. The normalizing directions are never averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {Ω : Type*} {P Q : ℕ → ℕ → Family ι X E}

open WordJet PowerSeries Meet.Sparse Meet.Weight

theorem linear_change (L : E →L[ℝ] ℝ) (p : FormalMultilinearSeries ℝ X E)
    (k n : ℕ) (x y : X) :
    ((L.compFormalMultilinearSeries p).changeOriginSeries k).partialSum n x
      (fun _ => y) = L ((p.changeOriginSeries k).partialSum n x (fun _ => y)) := by
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.changeOriginSeries,
    _root_.sum_apply, FormalMultilinearSeries.changeOriginSeriesTerm_apply, map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem space_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Space Ω E F) {v : ι → E}
    (he : (fun z : ι × Ω => T.read z.2 (v z.1)) =O[l ×ˢ ⊤] fun z => a z.1) :
    v =O[l] a := by
  obtain ⟨C,hC,hc⟩ := he.exists_pos
  obtain ⟨s,hs,t,ht,hst⟩ := eventually_prod_iff.mp hc.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hs] with i hi
  exact T.norming _ _ (mul_nonneg hC.le (norm_nonneg _))
    fun ω => hst hi (eventually_top.mp ht ω)

abbrev Index (ι X Ω : Type*) := (ι × X) × Ω

def row (T : Space Ω E ℝ) (p : Family ι X E) (z : Index ι X Ω) :
    FormalMultilinearSeries ℝ X ℝ :=
  (T.read z.2).compFormalMultilinearSeries (p z.1.1)

/-- A pair of reports, prior to comparing the two endpoints. They can
be selected separately at each retained degree and accuracy. -/
def Report (l : Filter ι) (a : ι → ℝ) (x : ι → X) (T : Space Ω E ℝ)
    (p q : Family ι X E) (k : ℕ) : Prop :=
  ∃ (H : Index ι X Ω → History) (z : ∀ i, Thread.Path (H i))
      (V : Index ι X Ω → Change) (B D : ℕ) (L U c : ℝ) (F : Index ι X Ω → ℝ),
    Change.Joint ((l ×ˢ ⊤) ×ˢ ⊤) (fun i => a i.1.1) H z V k B D L U c F ∧
    (∀ j, ∀ᶠ i : Index ι X Ω in ((l ×ˢ ⊤) ×ˢ ⊤), coeff j (V i).atSource =
      coeff j (along (row T p i) (x i.1.1) (direction i.1))) ∧
    (∀ᶠ i : Index ι X Ω in ((l ×ˢ ⊤) ×ˢ ⊤), coeff k (V i).atTarget =
      row T q i k (fun _ => direction i.1))

theorem Report.compare {T : Space Ω E ℝ} {k : ℕ}
    (h : Report l a x T p q k) (ha : PositiveScale l a) (R : ℕ) :
    ∀ᶠ m in atTop, (fun z : ι × X => term (q ∘ Prod.fst) k direction z -
      term (rebase p x m ∘ Prod.fst) k direction z)
      =O[l ×ˢ ⊤] fun z => a z.1 ^ R := by
  obtain ⟨H,z,V,B,D,L,U,c,F,hv,h₁,h₂⟩ := h
  have ht : Tendsto (fun z : Index ι X Ω => z.1.1) ((l ×ˢ ⊤) ×ˢ ⊤) l :=
    tendsto_fst.comp tendsto_fst
  have hp : PositiveScale ((l ×ˢ ⊤) ×ˢ ⊤) (fun z : Index ι X Ω => a z.1.1) :=
    ⟨ht.eventually ha.pos,ha.zero.comp ht⟩
  filter_upwards [hv.directional hp (row T p) (row T q)
    (fun i => x i.1.1) (fun i => direction i.1) h₁ h₂ R] with m hm
  refine space_bound T (hm.congr_left fun i => ?_)
  simp only [term, row, rebase, Function.comp_apply, map_sub, linear_change,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem Common.of_reports (T : Space Ω E ℝ) (ha : PositiveScale l a)
    (h : ∀ k : ℕ, ∀ᶠ B in atTop, ∀ᶠ D in atTop, Report l a x T (P B D) (Q B D) k) :
    Common l a x P Q := by
  intro k R
  filter_upwards [h k] with B hb
  exact hb.mono fun _ hd => hd.compare ha R

variable {Z W : ι → E} {A A' : ι → ℝ} {n n' : ι → ℕ}
    {G G' : ι → ℕ → FormalMultilinearSeries ℝ X E}

theorem of_reports (T : Space Ω E ℝ)
    (hp : Data l T A n p Z G) (hq : Data l T A' n' q W G')
    (ha : PositiveScale l a) (hx : ∀ᶠ s in l, ‖x s‖ ≤ a s)
    (h₀ : Room l a A n) (h₁ : Room l a A' n')
    (h : ∀ k : ℕ, ∀ᶠ B in atTop, ∀ᶠ D in atTop,
      Report l a x T (T.layer a G B D) (T.layer a G' B D) k) :
    Translates l a x p q :=
  of_estimates (hp.estimate ha h₀) (hq.estimate ha h₁) ha hx (Common.of_reports T ha h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
