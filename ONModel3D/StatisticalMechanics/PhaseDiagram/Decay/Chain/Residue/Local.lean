module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread

/-! The labels at two points carried by a lattice motion: the word at `p` together with
the carried word at `p` reads like the words at `p` and at the image point, uniformly in the
image point and in the motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε K D δ : ℝ} {p q q' : Space} {R L : ℕ}

/-- The window of a residue on the lattice. -/
def shell (L : ℕ) (ε : ℝ) (p : Space) (R : ℕ) : Site →₀ ℝ := sample R L fun x => well ε (x - p)

theorem ring_shell (hε : 0 < ε) (L : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) (s : Bool) (p : Space),
    1 ≤ R → 1 ≤ L → Ring K R ε p (.wave s (shell L ε p R)) := by
  obtain ⟨K,hK,hw⟩ := exists_well_bound
  refine ⟨max (27 * (L:ℝ) ^ 3 * (K / ε ^ 2)) 1,le_max_right _ _,fun R s p hR hL =>
    ⟨(weight_sample (fun x => hw ε hε _) hL hR).trans (le_max_left _ _),fun x hx => ?_⟩⟩
  have h := well_region hε p (sample_support hx).2
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem ring_carried (hε : 0 < ε) (L : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (s : Bool) (p q : Space) (e : Equiv.Perm Site), 1 ≤ L → Carries R e p q →
      Ring K R ε q (.wave s ((shell L ε p R).mapDomain e)) := by
  obtain ⟨K,hK,h1⟩ := ring_shell hε L
  have hev : ∀ᶠ R : ℕ in atTop, 8 / ε ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨K,hK,?_⟩
  filter_upwards [hev,eventually_ge_atTop 1] with R h2 hR s p q e hL he
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h3 : 4 / (R:ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ hε] at h2
    linarith
  refine ⟨(weight_push e (.wave s (shell L ε p R))).trans (h1 R s p hR hL).1,fun x hx => ?_⟩
  have h4 := carried_near hε he hx
  exact ⟨by linarith [h4.1],by linarith [h4.2]⟩

theorem dot_pole (hK : 1 ≤ K) (hR : 1 ≤ R) (s : Bool) (p : Space) :
    Dot K R p (.pole s (corner R p)) := by
  refine ⟨hK,fun x hx => ?_⟩
  rw [Finset.mem_singleton.mp hx]
  exact norm_corner_le hR p

theorem dot_site (hK : 1 ≤ K) (hR : 1 ≤ R) (s : Bool) (p : Space) :
    Dot K R p (.site s (corner R p)) := by
  refine ⟨by simpa [Atom.site,Atom.weight] using hK,fun x hx => ?_⟩
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
  exact norm_corner_le hR p

/-- The carried window may be replaced by the window at the image point in the three words
which occur, uniformly. -/
theorem carried_word (hb : Bounded i j ν) (hε : 0 < ε) (hL : 1 ≤ L) (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ (p q r : Space) (e : Equiv.Perm Site) (s : Bool) (U V : List Atom)
      (b a a' : Atom), ‖p‖ + 2 * ε < L → ‖q‖ + 2 * ε < L → ‖q‖ ≤ D → ‖r‖ ≤ D → 6 * ε ≤ ‖r - q‖ →
        Carries R e p q → (∃ K, b = .pole K (corner R q) ∨ b = .site K (corner R q)) →
        (∃ K, a' = .pole K (corner R r) ∨ a' = .site K (corner R r)) →
        (∃ K, a = .wave K (shell L ε r R)) → U.Sublist [a,a'] → V.Sublist [b] →
          |mean i j ν R (U ++ .wave s ((shell L ε p R).mapDomain e) :: V) -
            mean i j ν R (U ++ .wave s (shell L ε q R) :: V)| ≤ η := by
  obtain ⟨K₁,hK₁,h1⟩ := ring_shell hε L
  obtain ⟨K₂,hK₂,h2⟩ := ring_carried hε L
  let K := max K₁ K₂
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  obtain ⟨M,R₀,hM,h3⟩ := swap_spread hb 4 (by positivity : 0 < ε / 8) (D + 2 * ε) hK
  have hev : ∀ᶠ R : ℕ in atTop, 16 / ε ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h2,window_move hε L L (by positivity : 0 < η / M),hev,eventually_ge_atTop R₀,
    eventually_ge_atTop 1] with R h2 h4 h16 hR₀ hR p q r e s U V b a a' hp hq hqD hr hrq he hb'
      ha' ha hU hV
  have hdot (c : Space) (d : Atom)
      (hd : ∃ K, d = .pole K (corner R c) ∨ d = .site K (corner R c)) : Dot K R c d := by
    obtain ⟨t,rfl | rfl⟩ := hd
    · exact dot_pole hK hR t c
    · exact dot_site hK hR t c
  have hra : Ring K R ε r a := by
    obtain ⟨t,rfl⟩ := ha
    exact ⟨(h1 R t r hR hL).1.trans (le_max_left _ _),(h1 R t r hR hL).2⟩
  have hs (w : Site →₀ ℝ) (hw : Ring K R ε q (.wave s w)) :
      Spread (ε / 8) (D + 2 * ε) K R (U ++ .wave s w :: V) :=
    (spread_two hε hR h16 hr hqD hrq hra (hdot r a' ha') hw (hdot q b hb')).sublist
      (hU.append ((List.Sublist.refl [Atom.wave s w]).append hV))
  have h5 := h3 R hR₀ U V s _ _ (by
    have h6 := hU.length_le
    have h7 := hV.length_le
    simp only [List.length_cons,List.length_nil] at h6 h7
    omega) (hs _ ⟨(h2 s p q e hL he).1.trans (le_max_right _ _),(h2 s p q e hL he).2⟩)
    (hs _ ⟨(h1 R s q hR hL).1.trans (le_max_left _ _),(h1 R s q hR hL).2⟩)
  refine h5.trans ?_
  calc M * _ ≤ M * (η / M) := by
        gcongr
        exact h4 p q e s hp hq he
    _ = η := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
