module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Control
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Region
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Bound

/-! Fixed-window estimates for the determinant at a common inverse
temperature. Averaging takes place on two small cubes outside the
insertion wall. Only the prediction of the insertion needs a bounded
moment, and the remote functional needs only a single finite exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter MeasureTheory Direction Synchronous PhaseDiagram QuantumFieldTheory.SpinField
open NonGaussian (IsBoundaryPhase)
open NonGaussian.Threshold (axial)
open Decay.Tensor (corner)
open scoped ENNReal

/-- The lattice scale and the physical-to-lattice rounding map. -/
structure Scale (β : ℝ) (F : ℕ → Frame) (R : ℕ → ℕ) : Prop where
  grow : Tendsto R atTop atTop
  unit : ∀ᶠ i in atTop, (F i).a ^ 2 = axial (XY.freeState β) (R i)
  sites : ∀ᶠ i in atTop, (F i).site = corner (R i)

/-- The finite input in a single frame. The local moments and the norm
bound use the same free reference volume Λ. -/
structure Estimate (β : ℝ) (F : Frame) (R : ℕ) (y : Point) (B J n : ℕ)
    (C D : ℝ) (Λ : Finset Site) : Prop where
  contains : box (B*R) ⊆ Λ
  insertion : DependsOn (F.X y) (box (B*R) : Set Site)
  exterior : DependsOn F.Y (Grid.interior R J y : Set Site)ᶜ
  finite : (∫ σ, |predict β (Grid.interior R J y) (F.X y) σ|^(2*n)
    ∂(XY.freeLaw β Λ).toMeasure) ≤ D
  full : (∫ σ, |predict β (Grid.interior R J y) (F.X y) σ|^(2*n)
    ∂(XY.freeState β).toMeasure) ≤ D
  remote : ∀ V : Reading, DependsOn V (box (B*R) : Set Site) →
    |F.ell β V| ≤ C * (eLpNorm V (n : ℝ≥0∞) (XY.freeLaw β Λ).toMeasure).toReal

/-- Fix an outer box size B, then an inner wall ratio J.
Both choices precede the mesh limit. -/
def Local (β : ℝ) (F : ℕ → Frame) (R : ℕ → ℕ) (y : Point) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ᶠ J : ℕ in atTop,
    ∃ (n : ℕ) (C D : ℝ), 0 < n ∧ 0 ≤ C ∧
      ∀ᶠ i in atTop, ∃ Λ, Estimate β (F i) (R i) y B J n C D Λ

variable {β C D M : ℝ} {x y z : Point} {L B J n : ℕ}

theorem Estimate.quadratic {F : Frame} {R : ℕ} {Λ : Finset Site}
    (he : Estimate β F R y B J n C D Λ) (hβ : 0 ≤ β) (hn : 0 < n) (hc : 0 ≤ C)
    (hs : F.site = corner R) (hJ : 1 ≤ J) (hR : J ≤ R) (hL : J ≤ L)
    (hx : 8 / (J : ℝ) < dist y x) (hz : 8 / (J : ℝ) < dist y z)
    (hx' : ‖x‖ + 4 ≤ B) (hy' : ‖y‖ + 4 ≤ B) (hz' : ‖z‖ + 4 ≤ B)
    (hb : bubble β (Grid.support x z R) (Grid.weight (R/L) F.a) ≤ M) :
    F.quadratic β y (Grid.sample R (R/L) x z) ≤ secondBound M C D n := by
  have hi := Grid.support_separated hJ hR hL hx hz hx' hz'
  have ht := Grid.interior_inside hy' hJ hR
  have hq := Grid.charge_eq (k := R/L) (x := x) (z := z) (hJ.trans hR) hs
  unfold Frame.quadratic
  rw [second_predict β _ he.exterior _ (fun j => by
    rw [hq j]
    exact charge_depends (B := (Grid.interior R J y : Set Site)ᶜ)
      (hi _).2 (hi _).2)]
  exact second_le hβ (fun i => he.contains (hi i).1)
    (Grid.weight_nonneg F.a) Grid.pair_injective hq
    (Grid.weight_bound F.a) hb hn hc (predict_depends he.insertion ht)
    (fun i => (hi i).1) he.finite he.full he.remote

variable {F : ℕ → Frame} {R : ℕ → ℕ} [IsBoundaryPhase β]

theorem Local.localized (hc : Local β F R y) (hs : Scale β F R)
    (hg : AxialPower β) (hyx : y ≠ x) (hyz : y ≠ z) : Localized β F y x z := by
  intro U hU
  have hbig (p : Point) : ∀ᶠ B : ℕ in atTop, ‖p‖ + 4 ≤ (B:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨B,hx,hy,hz,hb⟩ := ((hbig x).and ((hbig y).and ((hbig z).and hc))).exists
  obtain ⟨J,hJ,hxy,hzy,n,C,D,hn,hC,he⟩ := ((eventually_ge_atTop 1).and
    ((Grid.gap hyx).and ((Grid.gap hyz).and hb))).exists
  obtain ⟨L,hL,hU'⟩ := ((eventually_ge_atTop J).and (Grid.small hU)).exists
  obtain ⟨M,_,hm⟩ := Grid.control hg (hJ.trans hL)
  refine ⟨fun i => Grid.sample (R i) (R i/L) x z, secondBound M C D n, ?_⟩
  filter_upwards [hs.grow.eventually_ge_atTop J, hs.unit, hs.sites, he] with i hR ha ht h
  obtain ⟨Λ,hΛ⟩ := h
  have hr := hJ.trans hR
  exact ⟨hU' (R i) hr, hΛ.quadratic (NonGaussian.Threshold.beta_pos (β := β)).le
    hn hC ht hJ hR hL hxy hzy hx hy hz (hm _ hr _ ha x z)⟩

theorem local_identity {m l : Pair} {f h : Triple} (hs : Scale β F R)
    (hg : AxialPower β) (hl : Limits β F m l f h)
    (hv : ∀ y, Vanishing β F y) (hc : ∀ y, Local β F R y) :
    ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z :=
  identity (NonGaussian.Threshold.beta_pos (β := β)).le hl hv
    (fun y _ _ _ hyx hyz => (hc y).localized hs hg hyx hyz)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
