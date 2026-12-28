module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference

/-!
# Uniform separation for the paired remainder

A subsequence of offending tuples has a separated limit. Fill the
unused mesh indices with lattice approximations to that limit, so the
moving-point hypothesis on the original sequence applies directly.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


theorem extend_points {φ : ℕ → ℕ} (hφ : StrictMono φ) (hn : Tendsto n atTop atTop)
    {ξ : ℕ → Fin m → Site} {ζ : Config 2 m}
    (hξ : Tendsto (fun j => position (mesh (n (φ j))) ∘ ξ j) atTop (𝓝 ζ)) :
    ∃ y : ℕ → Fin m → Site, (∀ j, y (φ j) = ξ j) ∧
      Tendsto (fun j => position (mesh (n j)) ∘ y j) atTop (𝓝 ζ) := by
  classical
  let b (k : ℕ) := meshSite (n k - 1) ∘ ζ
  let y (k : ℕ) := if h : ∃ j, φ j = k then ξ h.choose else b k
  have he (j) : y (φ j) = ξ j := by
    have hh : ∃ i, φ i = φ j := ⟨j,rfl⟩
    rw [show y (φ j) = ξ hh.choose from dite_eq_left hh, hφ.injective hh.choose_spec]
  have hb : Tendsto (fun k => position (mesh (n k)) ∘ b k) atTop (𝓝 ζ) :=
    (tendsto_meshConfig ζ).comp ((tendsto_sub_atTop_nat 1).comp hn)
  refine ⟨y, he, ?_⟩
  intro T hT
  change ∀ᶠ k in atTop, position (mesh (n k)) ∘ y k ∈ T
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hξ.eventually hT)
  filter_upwards [eventually_ge_atTop (φ N), hb.eventually hT] with k hk hk'
  by_cases hi : ∃ i, φ i = k
  · obtain ⟨j,rfl⟩ := hi
    rw [he]
    exact hN _ (hφ.le_iff_le.mp hk)
  · rw [show y k = b k from dite_eq_right hi]
    exact hk'

def VanishingWords (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (v : ℝ) (X : ℕ → Observable) : Prop :=
  ∀ m : ℕ, ∀ l : Fin m → Fin 2, ∀ r : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ k in atTop,
    ∀ ξ : Fin m → Site, (∀ i, ξ i ∈ Report.regionAt 128 v (n k)) →
      pairMask m r (position (mesh (n k)) ∘ ξ) ≠ 0 →
        |pairing ν (X k) (spinWord z (mesh (n k)) l ξ)| ≤ d

variable {U V : PointSource n} {x : ℕ → Site} {y : Point 2} {c : ℝ}

theorem vanishing_single (hi : U.Invisible ν (magneticTests z)) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) : VanishingWords ν z n v U.X :=
  fun _ l r _ hd => Report.separated_quiet hi hn hv 128 l r hd

theorem vanishing_pair (h : PairFactor ν z U V x y c) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) (hy : Report.extent 128 v < ‖y‖) :
    VanishingWords ν z n v
      (fun j => residual (U.X j) (fun σ => V.X j (moveSpin (x j) σ)) c) := by
  intro m l r d hd
  let R := Report.extent 128 v
  let L : Set (Config 2 m) :=
    (Metric.closedBall 0 |R| ∩ {ζ | ∀ i, v ≤ ‖ζ i‖}) ∩ tsupport (pairMask m r)
  have hc : IsClosed {ζ : Config 2 m | ∀ i, v ≤ ‖ζ i‖} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i).norm
  have hL : IsCompact L := ((isCompact_closedBall _ _).inter_right hc).inter_right
    (isClosed_tsupport _)
  by_contra! hf
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (hf.and_eventually (Report.region_bounds hn hv 128))
  choose ξ hs hp he using fun j => (hbad j).1
  have hmem (j : ℕ) : position (mesh (n (φ j))) ∘ ξ j ∈ L := by
    have hu := (hbad j).2
    refine ⟨⟨?_, fun i => (hu _ (hs j i)).1.le⟩, subset_tsupport _ (hp j)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).mpr
      fun i => (hu _ (hs j i)).2.trans (le_abs_self R)
  obtain ⟨ζ,hζ,ψ,hψ,hl⟩ := hL.tendsto_subseq hmem
  have hne (i : Fin m) : ζ i ≠ 0 := norm_pos_iff.mp (hv.trans_le (hζ.1.2 i))
  have hy' (i : Fin m) : ζ i ≠ y := by
    have hb := hζ.1.1
    rw [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg
      (show 0 ≤ R by unfold R Report.extent; positivity)] at hb
    exact fun e => hy.not_ge (by rw [← e]; exact (norm_le_pi_norm ζ i).trans hb)
  obtain ⟨u,hu,ht⟩ := extend_points (hφ.comp hψ) hn (ξ := ξ ∘ ψ) hl
  have hv' := h m l ζ (pairMask_injective _ _ _ hζ.2) hne hy' u ht
  have ha := hv'.abs
  rw [abs_zero] at ha
  obtain ⟨j, hj⟩ := ((hφ.comp hψ).tendsto_atTop.eventually (ha.eventually_le_const hd)).exists
  rw [hu j] at hj
  apply (he (ψ j)).not_ge
  rw [pairing_residual _ _ (U.bounded _) ((V.bounded _).translate _) (spinWord_bounded _ _ _ _)]
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
