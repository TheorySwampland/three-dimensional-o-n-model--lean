module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Bridge

/-! Finite two-panel avoidance at the prescribed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy NonGaussian
open Equator.Window
open Equator.Window.Ramp White
open Equator.Window.Ramp.Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open scoped ENNReal

variable {ν : Channel.State} {d : Rate} {l n B q k : ℕ} {M δ m K C E γ : ℝ}
    {g : Problem n M δ m B} {Ω : Type} [MeasurableSpace Ω]

structure CrossAvoids (g : Problem n M δ m B) (hδ : 0 < δ) (i : Fin n) (ν : Channel.State)
    (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site) (q p k : ℕ) (K : ℝ) : Prop where
  measurable : ∀ f : Finset Site → ℝ≥0∞, Measurable fun ω => f (A ω)
  count : ∀ ω, ∃ S : Finset (Site × Site), g.J ∪ A ω = S.biUnion Layer.rect ∧ (S.card : ℝ) ≤ m^q
  avoids : Bridge.Mean ν ρ (g.corridor hδ i).left.band (g.corridor hδ i).right.band
    (fun ω => g.J ∪ A ω) g.Λ g.R (K / m ^ (Bridge.exponent p (q+k)))

theorem CrossAvoids.of_avoids (hm : 1 ≤ m) (hK : 0 ≤ K) {hδ : 0 < δ}
    {i : Fin n} {ρ : ProbabilityMeasure Ω} {A : Ω → Finset Site} {p : ℕ}
    (ha : g.Avoids hδ i ν ρ A q (p+k) K) :
    CrossAvoids g hδ i ν ρ A q p k K := by
  have hp : Bridge.exponent p (q+k) ≤ Bridge.exponent (p+k) (q+2) := by
    unfold Bridge.exponent Bridge.degree
    omega
  refine ⟨ha.measurable, ha.count, ha.avoids.finite, ha.avoids.bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK
    (pow_pos (zero_lt_one.trans_le hm) _) (pow_le_pow_right₀ hm hp)) (sq_nonneg _)

theorem cross_le (a : Bridge.Calibration ν E C γ) (d : Rate) (l q k : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ m : ℝ in atTop, ∀ {n B : ℕ} {M δ : ℝ} (g : Problem n M δ m B)
      (h : Range d l M δ m), 0 < B → 8*m ≤ (B : ℝ) →
      ∀ (i : Fin n) (u : Fin n → ℝ), u ∈ cube (Fin n) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site),
        (∀ ω, A ω ⊆ g.center i) → CrossAvoids g h.positive i ν ρ A q (l*d.p+1) k K →
      ∀ L R : Panel, L.Fits (g.corridor h.positive i).left.band ((2*m^l)^(32*d.p)) →
        R.Fits (g.corridor h.positive i).right.band ((2*m^l)^(32*d.p)) →
        Disjoint (g.seen (i.val+1) u) L.read → Disjoint (g.seen (i.val+1) u) R.read →
        (∫⁻ ω, ENNReal.ofReal (g.cross (boxSum ν B) i u (A ω) L R) ∂ρ.toMeasure) ≤
          ENNReal.ofReal (1 / m^k) := by
  filter_upwards [Bridge.finite_decay a (l*d.p+1) q k hk] with m hdec
  intro n B M δ g h hb ht i u hu Ω inst ρ A hs w L R hL hR h₁ h₂
  let G := g.corridor h.positive i
  let D := g.seen (i.val+1) u
  let T := (2*m^l)^(32*d.p)
  have hw : 1 / G.width ≤ m := (div_le_div_of_nonneg_left zero_le_one h.positive
    (g.width_bound h.positive i)).trans h.radius
  have hr : 8*m ≤ g.R := ht.trans (Nat.cast_le.mpr g.unit_le)

  have hD := g.limited (k := i.val+1) hu (zero_le_one.trans h.fixed) (zero_le_one.trans h.one)
  have hl : L.support ⊆ g.W :=
    hL.1.trans (sdiff_subset.trans ((ball_mono G.left.two).trans
      ((subset_neighborhood _).trans (g.interior hb))))
  have hr' : R.support ⊆ g.W :=
    hR.1.trans (sdiff_subset.trans ((ball_mono G.right.two).trans
      ((subset_neighborhood _).trans (g.interior hb))))
  have ha (ω : Ω) : A ω ⊆ g.W :=
    (hs ω).trans ((g.center_left h.positive i).trans sdiff_subset)
  have hg (ω : Ω) : g.J ∪ A ω ⊆ g.Λ := (union_subset g.jin (ha ω)).trans g.contains
  have hf (Y : Panel) (hy : Disjoint D Y.read) : Disjoint D.toRight (Bridge.tags Y) := by
    rw [← Bridge.tags_read] at hy
    exact disjoint_left.mpr fun j hj hj' =>
      disjoint_left.mp hy (mem_toRight.mp hj) (mem_image_of_mem _ hj')
  have hq := g.normalize a.free hb h.cap h.one h.normal
  let F := fun S : Finset Site => g.cross (boxSum ν B) i u S L R
  have hp (ω : Ω) : 0 ≤ F (A ω) :=
    (submodular (g.resamples hb) (boxSum ν B)).cmi_nonneg_of_disjoint
      (read_disjoint (G.side.mono hL.1 hR.1))
  have hi := plan_integrable ρ ha w.measurable F hp
  have he : (fun ω => cmi (White.H (volumeLaw betaChi g.Λ 0 g.σ) (boxSum ν B))
      L.read (labels (g.J ∪ A ω) D.toRight) R.read) = fun ω => F (A ω) :=
    funext fun ω => (g.cross_eq _ i u hl hr' (ha ω)).symm

  have hv := hdec G hw hr g.σ (T := T) (NonGaussian.Threshold.boxSum_pos a.free B) hq
    ρ (fun _ => L) (fun _ => R) (fun _ => D.toRight) (fun ω => g.J ∪ A ω)
    (fun _ => hL) (fun _ => hR) (fun _ => hD.raise h.table)
    (fun _ => hf L h₁) (fun _ => hf R h₂) hg (fun _ => g.panel_local _ _) g.room w.count w.avoids
  change Integrable (fun ω => cmi (White.H (volumeLaw betaChi g.Λ 0 g.σ) (boxSum ν B))
      L.read (labels (g.J ∪ A ω) D.toRight) R.read) ρ.toMeasure →
    (∫ ω, cmi (White.H (volumeLaw betaChi g.Λ 0 g.σ) (boxSum ν B))
      L.read (labels (g.J ∪ A ω) D.toRight) R.read ∂ρ.toMeasure) ≤ 1 / m ^ k at hv
  rw [he] at hv
  change (∫⁻ ω, ENNReal.ofReal (F (A ω)) ∂ρ.toMeasure) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_le_ofReal (hv hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
