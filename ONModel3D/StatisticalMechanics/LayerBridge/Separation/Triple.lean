module

public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.Window

/-! The positive continuous density of three separated rows,
os/vector/bridge.md, lines 19–35 and 97–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory LayerChain Prism PhaseDiagram

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {k : Fin 3}

private theorem integral_join {U V : Finset Site} (e : ↥U ⊕ ↥B ≃ ↥V)
    {G : Pattern N V → ℝ} (hc : Continuous G) :
    (∫ η, G η ∂reference N V) =
      ∫ x, ∫ y, G (joinSpins N e (y, x)) ∂reference N U ∂reference N B :=
  integral_joinSpins e (F := G)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem exists_triple (hg : IsGibbsState β μ) (hB : ∀ x ∈ B, x k = 0)
    {i j l : ℤ} (hij : i < j) (hjl : j < l) :
    ∃ p : C(Pattern N B × Pattern N B × Pattern N B, ℝ), (∀ q, 0 < p q) ∧
      ∀ F : C(Pattern N B × Pattern N B × Pattern N B, ℝ),
        (∫ σ, F (rowAt k B i σ, rowAt k B j σ, rowAt k B l σ) ∂μ.toMeasure) =
          ∫ x, ∫ y, ∫ z, F (x, y, z) * p (x, y, z)
            ∂reference N B ∂reference N B ∂reference N B := by
  let W (s : ℤ) := B.image fun x => x + Pi.single k s
  have ht {s : ℤ} {x : Site} (hx : x ∈ W s) : x k = s := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [Pi.add_apply, hB u hu, Pi.single_eq_same, zero_add]
  have hd {s t : ℤ} (h : s ≠ t) : Disjoint (W s) (W t) :=
    Finset.disjoint_left.mpr fun _ hs ht' => h ((ht hs).symm.trans (ht ht'))
  -- The left summand is integrated first, so join the last row to the middle one.
  let U := W l ∪ W j
  let V := U ∪ W i
  let d : ↥B ⊕ ↥B ≃ ↥U :=
    ((shiftEquiv B (Pi.single k l)).sumCongr (shiftEquiv B (Pi.single k j))).trans
      (Equiv.Finset.union _ _ (hd hjl.ne'))
  have hu : Disjoint U (W i) := Finset.disjoint_union_left.mpr
    ⟨hd (hij.trans hjl).ne', hd hij.ne'⟩
  let e : ↥U ⊕ ↥B ≃ ↥V := ((Equiv.refl ↥U).sumCongr (shiftEquiv B (Pi.single k i))).trans
    (Equiv.Finset.union _ _ hu)
  let J : C(Pattern N B × Pattern N B × Pattern N B, Pattern N V) :=
    ⟨fun q => joinSpins N e (joinSpins N d (q.2.2, q.2.1), q.1),
      (continuous_joinSpins e).comp (((continuous_joinSpins d).comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))).prodMk
          continuous_fst)⟩
  let Q := windowDensity N V (β, μ)
  refine ⟨Q.comp J, fun q => windowDensity_pos β μ (J q), ?_⟩
  intro F
  let G : C(Pattern N V, ℝ) :=
    ⟨fun η => F (fun x => η (e (.inr x)), fun y => η (e (.inl (d (.inr y)))),
      fun z => η (e (.inl (d (.inl z))))),
      F.continuous.comp ((continuous_pi fun x => continuous_apply (e (.inr x))).prodMk
        ((continuous_pi fun y => continuous_apply (e (.inl (d (.inr y))))).prodMk
          (continuous_pi fun z => continuous_apply (e (.inl (d (.inl z)))))))⟩
  have hG (x y z : Pattern N B) : G (joinSpins N e (joinSpins N d (z, y), x)) = F (x, y, z) := by
    simp only [G, ContinuousMap.coe_mk, joinSpins_left, joinSpins_right]
  change (∫ σ, observe G σ ∂μ.toMeasure) = _
  rw [integral_windowDensity (resamplesWindow_of_gibbs hg V)]
  refine (integral_join e (G.continuous.mul Q.continuous)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hc : Continuous (fun u => G (joinSpins N e (u, x)) * Q (joinSpins N e (u, x))) :=
    (G.continuous.mul Q.continuous).comp
      ((continuous_joinSpins e).comp (continuous_id.prodMk continuous_const))
  refine (integral_join d hc).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only
  rw [hG]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
