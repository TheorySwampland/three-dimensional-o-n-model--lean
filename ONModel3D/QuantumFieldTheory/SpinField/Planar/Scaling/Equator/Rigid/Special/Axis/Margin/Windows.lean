module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Window

/-! The same compact spacetime windows give the local vectors and the
physical approximants for the axis experiment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Geometry.Sector (cone wedge)
open UniqueCFT.Geometry.Cone (vertical)
open scoped ContDiff Topology

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem windows {N : Network E} (J : ℝ → Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hChart : Chart N)
    (hLocal : ∀ a d : ℝ, 0 < a → 0 < d → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ n, location a '' tsupport (spacetimeWindow f n) ⊆ cone (vertical (a + d)) →
        smearedVector (J a) f n ∈ N (cone (vertical (a + d))))
    (hWedge : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ t, g (-t) = g t) →
      ∀ᶠ L : ℝ in atTop, ∀ᶠ a : ℝ in atTop,
        ∀ n, location a '' tsupport (spacetimeWindow g n) ⊆ cone (vertical (a + L)) →
          let x := smearedVector (J a) g n
          let e := ∫ z, z.1 * ‖smearedTransform g n z‖ ^ 2 ∂σ
          Constants N x ∧
            (∀ t, a + L ≤ t → ∀ θ, FiniteForm (N (wedge t 0 θ)) x) ∧
            (∀ t, a + L ≤ t → ∃ b c : ℝ, ∀ θ,
              form (N (wedge t 0 θ)) x = t * e / 2 + b * Real.cos θ + c * Real.sin θ)) :
    Transfer.Windows τ (fun _ => N) (fun a => vector (J a)) := by
  refine ⟨fun a => vector_gram (J a) hm hq hcap, ?_, ?_⟩
  · intro a d ha hd f hf hfc ht
    change vector (J a) f ∈ N (cone (vertical (a + d)))
    exact (N (cone (vertical (a + d)))).isClosed.mem_of_tendsto
      (smearedVector_tendsto (J a) hm hq hcap f hf hfc)
      ((spacetimeWindow_in_cone hfc ht).mono fun n hn => hLocal a d ha hd f hf hfc n hn)
  · intro g hg hgc he
    obtain ⟨R, hR⟩ := hgc.isBounded.subset_ball (0 : ℝ)
    filter_upwards [hWedge g hg hgc he, eventually_gt_atTop (max R 0)] with L hL hLR
    filter_upwards [hL, eventually_gt_atTop (max R 0)] with a ha haR
    have ha0 := (le_max_right R 0).trans_lt haR
    have hL0 := (le_max_right R 0).trans_lt hLR
    have hsupport : tsupport g ⊆ Ioo (-a) L := by
      intro s hs
      have hsR : |s| < R := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hR hs
      exact ⟨(neg_lt_neg ((le_max_left R 0).trans_lt haR)).trans (abs_lt.mp hsR).1,
        (abs_lt.mp hsR).2.trans ((le_max_left R 0).trans_lt hLR)⟩
    obtain ⟨m, hm'⟩ := eventually_atTop.mp (spacetimeWindow_in_cone hgc hsupport)
    have hsmall (n : ℕ) := hm' (n + m) (Nat.le_add_left m n)
    refine ⟨hChart, fun n => smearedVector (J a) g (n + m),
      fun n => ∫ z, z.1 * ‖smearedTransform g (n + m) z‖ ^ 2 ∂σ,
      fun n => (ha (n + m) (hsmall n)).1, ?_, ?_, ?_⟩
    · intro n
      obtain ⟨_, hf, hw⟩ := ha (n + m) (hsmall n)
      exact ⟨add_pos ha0 hL0, hLocal a L ha0 hL0 g hg hgc (n + m) (hsmall n), hf, hw⟩
    · exact (smearedVector_tendsto (J a) hm hq hcap g hg hgc).comp (tendsto_add_atTop_nat m)
    · exact (smearedEnergy_tendsto hm hq hcap hg hgc).2.comp (tendsto_add_atTop_nat m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
